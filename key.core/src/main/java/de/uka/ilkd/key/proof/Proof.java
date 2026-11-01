/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.beans.PropertyChangeListener;
import java.io.PrintWriter;
import java.nio.file.Path;
import java.util.*;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.Consumer;
import java.util.function.Predicate;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.pp.AbbrevMap;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.proof.event.ProofDisposedEvent;
import de.uka.ilkd.key.proof.event.ProofDisposedListener;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.io.IntermediateProofReplayer;
import de.uka.ilkd.key.proof.mgt.ProofCorrectnessMgt;
import de.uka.ilkd.key.proof.mgt.ProofEnvironment;
import de.uka.ilkd.key.proof.reference.ClosedBy;
import de.uka.ilkd.key.proof.replay.CopyingProofReplayer;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyFactory;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.logic.Name;
import org.key_project.logic.Named;
import org.key_project.prover.indexing.RuleAppIndexMode;
import org.key_project.prover.proof.ProofObject;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.Strategy;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.lookup.Lookup;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 * A proof is represented as a tree whose nodes are created by applying rules on the current (open)
 * goals and dividing them up into several new subgoals. To distinguish between open goals (the ones
 * we are working on) and closed goals or inner nodes we restrict the use of the word goal to open
 * goals which are a subset of the proof tree's leaves. This proof class represents a proof and
 * encapsulates its tree structure. The {@link Goal} class represents a goal with all needed extra
 * information, and methods to apply rules. Furthermore, it offers services that deliver the open
 * goals, namespaces and several other information about the current state of the proof.
 */
@NullMarked
public class Proof implements ProofObject<Goal>, Named {

    /**
     * The time when the {@link Proof} instance was created.
     */
    private final long creationTime = System.currentTimeMillis();

    /**
     * Hands out {@link Node#serialNr() node serial numbers} for this proof. Monotonic and never
     * reused within a session -- pruning leaves gaps, and reloading renumbers contiguously from
     * zero -- so a node serial is a display/identity tag that never enters a sequent. Atomic so
     * that nodes created on parallel worker threads still receive distinct serials.
     */
    private final AtomicInteger nodeSerialCounter = new AtomicInteger();

    /**
     * name of the proof
     */
    private final Name name;

    /**
     * the root of the proof
     */
    private @Nullable Node root;

    /**
     * list with prooftree listeners of this proof attention: firing events makes use of array
     * list's random access nature
     */
    private static final Logger LOGGER = LoggerFactory.getLogger(Proof.class);

    private final List<ProofTreeListener> listenerList = new LinkedList<>();

    /**
     * list with the open goals of the proof
     */
    private ImmutableList<Goal> openGoals = ImmutableList.nil();

    /**
     * Mode specifying the rule app index to use. The field is read by the prover threads, hence,
     * volatile.
     */
    private volatile RuleAppIndexMode ruleAppIndexMode = RuleAppIndexMode.INTERACTIVE;

    /**
     * the number of open scopes of the rule app index mode
     */
    private final AtomicInteger openRuleAppIndexModeScopes = new AtomicInteger();

    /**
     * list with the closed goals of the proof, needed to make pruning in closed branches possible.
     * If the list needs too much memory, pruning can be disabled via the command line option
     * "--no-pruning-closed". In this case the list will not be filled.
     */
    private ImmutableList<Goal> closedGoals = ImmutableList.nil();

    /**
     * declarations &c, read from a problem file or otherwise
     */
    private KeyAst.@Nullable Declarations problemHeader = null;

    /**
     * the proof environment (optional)
     */
    private @Nullable ProofEnvironment env;

    /**
     * maps the Abbreviations valid for this proof to their corresponding terms.
     */
    private AbbrevMap abbreviations = new AbbrevMap();

    /**
     * the logic configuration for this proof, i.e., logic signature, rules etc.
     */
    private @Nullable InitConfig initConfig;

    /**
     * the environment of the proof with specs and java model
     */
    private @Nullable ProofCorrectnessMgt localMgt;

    /**
     * settings valid independent of a proof
     */
    private final ProofIndependentSettings pis;
    /**
     * when different users load and save a proof this vector fills up with Strings containing the
     * usernames.
     */
    public @Nullable List<String> userLog;

    /**
     * when load and save a proof with different versions of key this vector fills up with Strings
     * containing the GIT versions.
     */
    public @Nullable List<String> keyVersionLog;

    private long autoModeTime = 0;

    private @Nullable Strategy<Goal> activeStrategy;

    private @Nullable PropertyChangeListener settingsListener;

    /**
     * Set to true if the proof has been abandoned and the dispose method has been called on this
     * object.
     */
    private boolean disposed = false;

    /**
     * Set once an {@link EssentialProofListener} failed while handling an event: the step that
     * fired it may have left the proof or a goal inconsistent, so the running search is stopped
     * (the provers poll this), no new search may be started, but the proof object stays intact so
     * the user can still attempt to save it. Volatile: written from the (possibly worker) firing
     * thread, read by the prover loop(s) and the auto-mode control.
     */
    private volatile boolean erroneous = false;

    /**
     * list of rule app listeners
     */
    private final List<RuleAppListener> ruleAppListenerList =
        Collections.synchronizedList(new ArrayList<>(10));
    /**
     * Contains all registered {@link ProofDisposedListener}.
     */
    private final List<ProofDisposedListener> proofDisposedListener = new LinkedList<>();

    /**
     * The {@link Path} under which this {@link Proof} was saved the last time if available or
     * {@code null} otherwise.
     */
    private @Nullable Path proofFile;

    private @Nullable Lookup userData;

    /**
     * Whether closing the proof should emit a {@link ProofEvent}.
     */
    private boolean mutedProofCloseEvents = false;

    /**
     * constructs a new empty proof with name
     *
     * <p>
     * The strategy-listener lambda and the proof-services wiring operate on {@code this} while
     * the receiver is still under initialization (EISOP initialization check); safe here because
     * the listener only reacts to later strategy events and the services were set up by the
     * caller, suppressed with a scoped key. The init config is asserted present below, and its
     * services and the resulting Java model are guaranteed to be set up by the caller; the
     * dereferences of the (nullable) init config field and (nullable) services and Java model are
     * suppressed with a scoped key.
     */
    @SuppressWarnings({ "nullness:method.invocation.invalid", "nullness:dereference.of.nullable",
        "nullness:argument.type.incompatible", "nullness:assignment.type.incompatible" })
    private Proof(Name name, InitConfig initConfig) {
        this.name = name;
        assert initConfig != null : "Tried to create proof without valid services.";
        this.initConfig = initConfig;

        if (initConfig.getSettings() == null) {
            // if no settings have been assigned yet, take default settings
            initConfig.setSettings(new ProofSettings(ProofSettings.DEFAULT_SETTINGS));
        }

        final Services services = this.initConfig.getServices();
        services.setProof(this);
        this.proofFile =
            services.getJavaModel() != null ? services.getJavaModel().getInitialFile() : null;

        settingsListener = config -> updateStrategyOnGoals();

        localMgt = new ProofCorrectnessMgt(this);

        final ProofSettings settings =
            Objects.requireNonNull(initConfig.getSettings(),
                "Proof settings must be present to register the settings listener");
        settings.getStrategySettings().addPropertyChangeListener(settingsListener);

        pis = ProofIndependentSettings.DEFAULT_INSTANCE;
    }

    /**
     * initialises the strategies
     */
    private void initStrategy() {
        final InitConfig configuration = Objects.requireNonNull(initConfig,
            "Cannot initialize strategies without an init configuration");
        final ProofSettings settings =
            Objects.requireNonNull(configuration.getSettings(),
                "Cannot initialize strategies without proof settings");
        StrategyProperties activeStrategyProperties =
            settings.getStrategySettings().getActiveStrategyProperties();

        final Profile profile = getServices().getProfile();

        final Name strategy = settings.getStrategySettings().getStrategy();
        // A null strategy is possible (settings may hold no name); like the old code (which
        // evaluated supportsStrategyFactory(null) to false) this falls back to the default factory.
        if (strategy != null && profile.supportsStrategyFactory(strategy)) {
            setActiveStrategy(
                Objects.requireNonNull(profile.getStrategyFactory(strategy),
                    "The profile provides no strategy factory for the active strategy")
                        .create(this, activeStrategyProperties));
        } else {
            setActiveStrategy(
                Objects.requireNonNull(profile.getDefaultStrategyFactory(),
                    "The profile provides no default strategy factory")
                        .create(this, activeStrategyProperties));
        }
    }


    /**
     * constructs a new empty proof with name
     */
    public Proof(String name, InitConfig initConfig) {
        this(new Name(name), initConfig);
    }

    /**
     * The goal/root setup below operates on {@code this} while the receiver is still under
     * initialization (EISOP initialization check); safe here because the fresh {@link Node} and
     * {@link Goal} are fully constructed before being attached, suppressed with a scoped key. The
     * {@link #getServices()}, {@link #setRoot(Node)}, {@link #closed()} and
     * {@link #fireProofClosed()} calls operate on {@code this} in the same fashion; the
     * construction-time services and root node are set up in the previous lines of this
     * constructor, suppressed with a scoped key.
     */
    @SuppressWarnings({ "nullness:method.invocation.invalid", "nullness:argument.type.incompatible",
        "nullness:assignment.type.incompatible" })
    private Proof(String name, Sequent problem, TacletIndex rules, BuiltInRuleIndex builtInRules,
            InitConfig initConfig) {
        this(new Name(name), initConfig);

        final var rootNode = new Node(this, problem);
        final var firstGoal =
            new Goal(rootNode, rules, new BuiltInRuleAppIndex(builtInRules), getServices());
        openGoals = openGoals.prepend(firstGoal);
        setRoot(rootNode);

        if (closed()) {
            fireProofClosed();
        }
    }

    @Deprecated
    public Proof(String name, Sequent problem, KeyAst.@Nullable Declarations header,
            InitConfig initConfig,
            @Nullable Path proofFile) {
        this(name, problem, initConfig.createTacletIndex(), initConfig.createBuiltInRuleIndex(),
            initConfig);
        problemHeader = header;
        this.proofFile = proofFile;
    }

    public Proof(String name, JTerm problem, KeyAst.@Nullable Declarations header,
            InitConfig initConfig) {
        this(name,
            JavaDLSequentKit
                    .createSuccSequent(ImmutableList.singleton(new SequentFormula(problem))),
            initConfig.createTacletIndex(), initConfig.createBuiltInRuleIndex(), initConfig);
        problemHeader = header;
    }


    public Proof(String name, Sequent sequent, KeyAst.@Nullable Declarations header,
            TacletIndex rules,
            BuiltInRuleIndex builtInRules, InitConfig initConfig) {
        this(name, sequent, rules, builtInRules, initConfig);
        problemHeader = header;
    }


    /**
     * Cut off all reference such that it does not lead to a big memory leak if someone still holds
     * a reference to this proof object.
     */
    public void dispose() {
        if (isDisposed()) {
            return;
        }
        fireProofDisposing(new ProofDisposedEvent(this));
        clearAndDetachRuleAppIndexes();

        // Do required cleanup
        if (getServices() != null) {
            getServices().getSpecificationRepository().removeProof(this);
            // Drop the global JavaParserFacade resolution cache. It is a WeakHashMap whose values
            // strongly reference their own (weak) keys, so without this the proof's Services - and
            // thus the whole proof tree - would leak through it. See JavaParserFactory#dispose.
            var javaService = getServices().getJavaServiceOrNull();
            if (javaService != null) {
                javaService.getProgramFactory().dispose();
            }
        }
        if (localMgt != null) {
            localMgt.removeProofListener(); // This is strongly required because the listener is
            // contained in a static List
        }
        // remove setting listener from settings
        final InitConfig config = Objects.requireNonNull(initConfig,
            "Cannot remove the settings listener from an already disposed proof");
        final PropertyChangeListener listener =
            Objects.requireNonNull(settingsListener, "No settings listener is registered");
        Objects.requireNonNull(config.getSettings(), "The proof has no settings")
                .getStrategySettings().removePropertyChangeListener(listener);
        // set every reference (except the name) to null
        root = null;
        env = null;
        openGoals = ImmutableList.nil();
        closedGoals = ImmutableList.nil();
        problemHeader = null;
        abbreviations = new AbbrevMap();
        initConfig = null;
        localMgt = null;
        userLog = null;
        keyVersionLog = null;
        activeStrategy = null;
        settingsListener = null;
        disposed = true;
        userData = null;
        fireProofDisposed(new ProofDisposedEvent(this));
        // may now clean up proof disposed listeners too
        proofDisposedListener.clear();
    }


    /**
     * Returns true if the proof has been abandoned and the dispose method has been called on this
     * object. Should be asserted before proof object is accessed.
     */
    public boolean isDisposed() {
        return disposed;
    }


    /**
     * returns the name of the proof. Describes in short what has to be proved.
     *
     * @return the name of the proof
     */
    @Override
    public Name name() {
        return name;
    }


    public KeyAst.@Nullable Declarations header() {
        return problemHeader;
    }

    public @Nullable ProofCorrectnessMgt mgt() {
        return localMgt;
    }

    /**
     * returns a collection of the namespaces valid for this proof
     */
    public NamespaceSet getNamespaces() {
        return getServices().getNamespaces();
    }

    /**
     * returns the JavaInfo with the java type information
     */
    public JavaInfo getJavaInfo() {
        return getServices().getJavaInfo();
    }

    /**
     * returns the Services with the java service classes
     */
    public Services getServices() {
        return Objects.requireNonNull(initConfig,
            "Proof.getServices() may not be called after the proof was disposed").getServices();
    }

    public long getAutoModeTime() {
        return autoModeTime;
    }

    public void addAutoModeTime(long time) {
        autoModeTime += time;
    }


    /**
     * sets the variable, function, sort, heuristics namespaces
     */
    public void setNamespaces(NamespaceSet ns) {
        getServices().setNamespaces(ns);
        if (!Objects.requireNonNull(root, "Tried to set namespaces before the proof has a root")
                .leaf()) {
            throw new IllegalStateException("Proof: ProgVars set too late");
        }

        Goal fstGoal = openGoals().head();
        fstGoal.makeLocalNamespacesFrom(ns);
    }

    public @Nullable ProofEnvironment getEnv() {
        return env;
    }

    public void setEnv(ProofEnvironment env) {
        this.env = env;
    }

    public AbbrevMap abbreviations() {
        return abbreviations;
    }


    public @Nullable Strategy<Goal> getActiveStrategy() {
        if (activeStrategy == null) {
            initStrategy();
        }
        return activeStrategy;
    }


    public void setActiveStrategy(Strategy<Goal> activeStrategy) {
        this.activeStrategy = activeStrategy;
        getSettings().getStrategySettings().setStrategy(activeStrategy.name());
        updateStrategyOnGoals();

        // This could be seen as a hack; it's however important that OSS is
        // refreshed after strategy has been set, otherwise nothing will happen.
        OneStepSimplifier.refreshOSS(Objects.requireNonNull(root,
            "Tried to refresh the one-step simplifier before the proof has a root").proof());
    }


    private void updateStrategyOnGoals() {
        Strategy<Goal> ourStrategy = Objects.requireNonNull(getActiveStrategy(),
            "Cannot update the goals without an active strategy");

        for (Goal goal : openGoals()) {
            goal.setGoalStrategy(ourStrategy);
        }
    }


    public void clearAndDetachRuleAppIndexes() {
        // Taclet indices of the particular goals have to
        // be rebuilt
        for (Goal goal : openGoals()) {
            goal.clearAndDetachRuleAppIndex();
        }
    }


    /**
     * returns the root node of the proof
     */
    public @Nullable Node root() {
        return root;
    }


    /**
     * sets the root of the proof
     */
    public void setRoot(Node root) {
        if (this.root != null) {
            throw new IllegalStateException("Tried to reset the root of the proof.");
        } else {
            this.root = root;
            fireProofStructureChanged();
        }
    }

    /**
     * Hands out the next serial number for a {@link Node} of this proof. See
     * {@link #nodeSerialCounter} for the guarantees (monotonic, per-proof, prune leaves gaps).
     *
     * @return a fresh node serial number
     */
    public int getNextNodeSerialNr() {
        return nodeSerialCounter.getAndIncrement();
    }


    public ProofSettings getSettings() {
        final InitConfig configuration = Objects.requireNonNull(initConfig,
            "Proof.getSettings() may not be called after the proof was disposed");
        return Objects.requireNonNull(configuration.getSettings(),
            "The proof has no settings registered");
    }

    public ProofIndependentSettings getProofIndependentSettings() {
        return pis;
    }

    /**
     * Returns the list of open goals.
     *
     * @return list with the open goals
     */
    @Override
    public ImmutableList<Goal> openGoals() {
        return openGoals;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public int getOpenGoalCount() {
        return openGoals.size();
    }

    /**
     * Returns the list of closed goals, needed to make pruning in closed branches possible. If the
     * list needs too much memory, pruning can be disabled via the command line option
     * "--no-pruning-closed". In this case the list will not be filled.
     *
     * @return list with the closed goals
     */
    public ImmutableList<Goal> closedGoals() {
        return closedGoals;
    }

    /**
     * Returns the list of all, open and closed, goals.
     *
     * @return list with all goals.
     * @see #openGoals()
     * @see #closedGoals()
     */
    public ImmutableList<Goal> allGoals() {
        return openGoals.size() < closedGoals.size() ? closedGoals.prepend(openGoals)
                : openGoals.prepend(closedGoals);
    }

    /**
     * return the list of open and enabled goals
     *
     * @return list of open and enabled goals, never null
     * @author mulbrich
     */
    public ImmutableList<Goal> openEnabledGoals() {
        return filterEnabledGoals(openGoals);
    }

    /**
     * filter those goals from a list which are enabled
     *
     * @param goals non-null list of goals
     * @return sublist such that every goal in the list is enabled
     * @author mulbrich
     * @see Goal#isAutomatic()
     */
    private ImmutableList<Goal> filterEnabledGoals(ImmutableList<Goal> goals) {
        ImmutableList<Goal> enabledGoals = ImmutableList.nil();
        for (Goal g : goals) {
            if (g.isAutomatic() && !g.isLinked()) {
                enabledGoals = enabledGoals.prepend(g);
            }
        }
        return enabledGoals;
    }

    /**
     * removes the given goal and adds the new goals in list
     *
     * @param oldGoal the old goal that has to be removed from list
     * @param newGoals the Iterable<Goal> with the new goals that were result of a rule application
     *        on goal
     */
    @Override
    public void replace(Goal oldGoal, Iterable<Goal> newGoals) {
        openGoals = openGoals.removeAll(oldGoal);

        if (closed()) {
            fireProofClosed();
        } else {
            fireProofGoalRemoved(oldGoal);
            add(newGoals);
        }
    }

    /**
     * Close the given goals and all goals in the subtree below it.
     *
     * @param goalToClose the goal to close.
     */
    @Override
    public void closeGoal(Goal goalToClose) {
        Node closedSubtree = goalToClose.node().close();

        boolean b = false;
        Iterator<Node> it = closedSubtree.leavesIterator();
        Goal goal;

        // close all goals below the given goalToClose
        while (it.hasNext()) {
            goal = getOpenGoal(it.next());
            if (goal != null) {
                b = true;
                if (!GeneralSettings.noPruningClosed) {
                    closedGoals = closedGoals.prepend(goal);
                }
                remove(goal);
            }
        }

        if (b) {
            // For the moment it is necessary to fire the message ALWAYS
            // in order to detect branch closing.
            fireProofGoalsAdded(ImmutableList.nil());
        }
    }

    /**
     * Opens a previously closed node (the one corresponding to p_goal) and all its closed parents.
     *
     * <p>
     * This is, for instance, needed for the {@code MergeRule}: In a situation where a merge node
     * and its associated partners have been closed and the merge node is then pruned away, the
     * partners have to be reopened again. Otherwise, we have a soundness issue.
     * <p>
     * This will automatically add the goal to the list of open goals.
     * </p>
     *
     * @param goal The goal to be opened again.
     */
    public void reOpenGoal(Goal goal) {
        add(goal);
        goal.node().reopen();
        closedGoals = closedGoals.removeAll(goal);
        fireProofStructureChanged();
    }

    /**
     * removes the given goal from the list of open goals. Take care removing the last goal will
     * fire the proofClosed event
     *
     * @param goal the Goal to be removed
     */
    private void remove(Goal goal) {
        ImmutableList<Goal> newOpenGoals = openGoals.removeAll(goal);
        if (newOpenGoals != openGoals) {
            openGoals = newOpenGoals;
            if (closed()) {
                fireProofClosed();
            } else {
                fireProofGoalRemoved(goal);
            }
        }
    }

    /**
     * adds a new goal to the list of goals
     *
     * @param goal the Goal to be added
     * @deprecated use {@link #reOpenGoal(Goal)} when re-opening a goal
     */
    @Deprecated // eventually, this method should be made private
    public void add(Goal goal) {
        ImmutableList<Goal> newOpenGoals = openGoals.prepend(goal);
        if (openGoals != newOpenGoals) {
            openGoals = newOpenGoals;
            fireProofGoalsAdded(goal);
        }
    }


    /**
     * adds a list with new goals to the list of open goals
     *
     * @param goals the IList<Goal> to be prepended
     */
    public void add(ImmutableList<Goal> goals) {
        ImmutableList<Goal> newOpenGoals = openGoals.prepend(goals);
        if (openGoals != newOpenGoals) {
            openGoals = newOpenGoals;
        }

        // For the moment it is necessary to fire the message ALWAYS
        // in order to detect branch closing.
        fireProofGoalsAdded(goals);
    }

    /**
     * adds a list with new goals to the list of open goals
     *
     * @param goals the Iterable<Goal> to be prepended
     */
    @Override
    public void add(Iterable<Goal> goals) {
        ImmutableList<Goal> addGoals;
        if (goals instanceof ImmutableList<Goal> asList) {
            addGoals = asList;
        } else {
            addGoals = ImmutableList.fromList(goals);
        }
        add(addGoals);
    }


    /**
     * returns true if the root node is marked as closed and all goals have been removed
     */
    @Override
    public boolean closed() {
        return Objects.requireNonNull(root, "The proof does not have a root yet").isClosed()
                && openGoals.isEmpty();
    }

    /**
     * For all nodes in this proof: set the step index according to their position in the tree.
     */
    public void setStepIndices() {
        int stepIndex = 0;
        final Node proofRoot =
            Objects.requireNonNull(this.root(), "Cannot set step indices without a proof root");
        Iterator<Node> nodeIterator = proofRoot.subtreeIterator();
        while (nodeIterator.hasNext()) {
            Node node = nodeIterator.next();
            node.setStepIndex(stepIndex);
            stepIndex++;
        }
    }

    void removeOpenGoals(Collection<Node> toBeRemoved) {
        ImmutableList<Goal> newGoalList = ImmutableList.nil();
        for (Goal openGoal : openGoals()) {
            if (!toBeRemoved.contains(openGoal.node())) {
                newGoalList = newGoalList.append(openGoal);
            }
        }
        openGoals = newGoalList;
    }

    /**
     * Removes the given collection of Nodes from the closedGoals. Nodes in the given collection
     * which are not member of closedGoals are ignored. This method does not reopen the goals!
     * This has to be done via the method reOpenGoal() if desired.
     *
     * @param toBeRemoved the goals to remove
     */
    void removeClosedGoals(Collection<Node> toBeRemoved) {
        ImmutableList<Goal> newGoalList = ImmutableList.nil();
        for (Goal closedGoal : closedGoals) {
            if (!toBeRemoved.contains(closedGoal.node())) {
                newGoalList = newGoalList.prepend(closedGoal);
            }
        }
        closedGoals = newGoalList;
    }

    /**
     * Performs an undo operation on the given goal. This is equivalent to a pruning of the parent
     * node of the goal (if this parent node exists).
     *
     * @param goal the Goal where the last rule application gets undone
     */
    public synchronized void pruneProof(Goal goal) {
        final Node parent = goal.node().parent();
        if (parent != null) {
            pruneProof(parent);
        }
    }

    /**
     * Prunes the subtree beneath the node <code>cuttingPoint</code>, i.e. the node
     * <code>cuttingPoint</code> remains as the last node on the branch. As a result, an open goal
     * is associated with this node.
     *
     * @param cuttingPoint node below which to prune
     * @return the subtrees that have been pruned.
     */
    public synchronized @Nullable ImmutableList<Node> pruneProof(Node cuttingPoint) {
        return pruneProof(cuttingPoint, true);
    }

    public synchronized @Nullable ImmutableList<Node> pruneProof(Node cuttingPoint,
            boolean fireChanges) {
        assert cuttingPoint.proof() == this;
        if (getOpenGoal(cuttingPoint) != null) {
            return null;
        }
        // abort pruning if the node is closed and pruning in closed branches is disabled
        if (cuttingPoint.isClosed() && GeneralSettings.noPruningClosed) {
            return null;
        }

        ProofPruner pruner = new ProofPruner(this);
        if (fireChanges) {
            fireProofIsBeingPruned(cuttingPoint);
        }
        ImmutableList<Node> result = pruner.prune(cuttingPoint);
        if (fireChanges) {
            fireProofGoalsChanged();
            fireProofPruned(cuttingPoint);
        }
        return result;
    }

    /**
     * Makes a downwards directed breadth first search on the proof tree, starting with node
     * <code>startNode</code>. The visited notes are reported to the object <code>visitor</code>.
     * The first reported node is <code>startNode</code>.
     */
    public void breadthFirstSearch(Node startNode, ProofVisitor visitor) {
        ArrayDeque<Node> queue = new ArrayDeque<>();
        queue.add(startNode);
        while (!queue.isEmpty()) {
            Node currentNode = queue.poll();
            Iterator<Node> it = currentNode.childrenIterator();
            while (it.hasNext()) {
                queue.add(it.next());
            }
            visitor.visit(this, currentNode);
        }
    }


    /**
     * Bread-first search for the first node, that matches the given predicate.
     *
     * @param pred non-null test function
     * @return a node fulfilling {@code pred} or null
     *         <p>
     *         The (nullable) root is only enqueued when present; a polled node is then always
     *         present until the queue is empty, the unreachable null-check below is kept to
     *         satisfy the nullness checker.
     */
    public @Nullable Node findAny(Predicate<Node> pred) {
        Queue<Node> queue = new LinkedList<>();
        if (root != null) {
            queue.add(root);
        }
        while (!queue.isEmpty()) {
            Node cur = queue.poll();
            if (cur == null) {
                continue;
            }
            if (pred.test(cur)) {
                return cur;
            }
            Iterator<Node> iter = cur.childrenIterator();
            while (iter.hasNext()) {
                queue.add(iter.next());
            }
        }
        return null;
    }


    /**
     * Visits every node on the path from {@code child} up to (but not including) {@code parent}
     * via {@link Node#parent()}. Traversing past the root without reaching {@code parent} raises
     * an exception.
     *
     * @param child the starting node, below {@code parent} in the proof tree
     * @param parent the exclusive upper bound of the traversal
     * @param visitor the visitor to apply to each visited node
     */
    public void traverseFromChildToParent(Node child, Node parent, ProofVisitor visitor) {
        @Nullable
        Node current = child;
        do {
            final Node node = Objects.requireNonNull(current,
                "Proof tree traversal reached the root's parent; the tree has no such node");
            visitor.visit(this, node);
            current = node.parent();
        } while (current != parent);
    }

    /**
     * fires the event that the proof has been expanded at the given node
     */
    public void fireProofExpanded(Node node) {
        ProofTreeEvent e = new ProofTreeEvent(this, node);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofExpanded(e));
        }
    }

    /**
     * fires the event that the proof is being pruned at the given node
     */
    protected void fireProofIsBeingPruned(Node below) {
        ProofTreeEvent e = new ProofTreeEvent(this, below);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofIsBeingPruned(e));
        }
    }

    /**
     * fires the event that the proof has been pruned at the given node
     */
    protected void fireProofPruned(Node below) {
        ProofTreeEvent e = new ProofTreeEvent(this, below);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofPruned(e));
        }
    }


    /**
     * fires the event that the proof has been restructured
     */
    public void fireProofStructureChanged() {
        ProofTreeEvent e = new ProofTreeEvent(this);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofStructureChanged(e));
        }
    }


    /**
     * fires the event that a goal has been removed from the list of goals
     */
    protected void fireProofGoalRemoved(Goal goal) {
        ProofTreeEvent e = new ProofTreeEvent(this, goal);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofGoalRemoved(e));
        }
    }


    /**
     * fires the event that new goals have been added to the list of goals
     */
    protected void fireProofGoalsAdded(ImmutableList<Goal> goals) {
        ProofTreeEvent e = new ProofTreeEvent(this, goals);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofGoalsAdded(e));
        }
    }


    /**
     * fires the event that new goals have been added to the list of goals
     */
    protected void fireProofGoalsAdded(Goal goal) {
        fireProofGoalsAdded(ImmutableList.<Goal>nil().prepend(goal));
    }


    /**
     * fires the event that the proof has been restructured
     */
    public void fireProofGoalsChanged() {
        ProofTreeEvent e = new ProofTreeEvent(this, openGoals());
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofGoalsChanged(e));
        }
    }


    /**
     * fires the event that the proof has closed. This event fired instead of the proofGoalRemoved
     * event when the last goal in list is removed.
     */
    protected void fireProofClosed() {
        if (mutedProofCloseEvents) {
            return;
        }
        ProofTreeEvent e = new ProofTreeEvent(this);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.proofClosed(e));
        }
    }

    /**
     * Fires the event {@link ProofTreeListener#notesChanged(ProofTreeEvent)} to all listener.
     *
     * @param node The changed {@link Node}.
     */
    protected void fireNotesChanged(Node node) {
        ProofTreeEvent e = new ProofTreeEvent(this, node);
        synchronized (listenerList) {
            notifyListeners(listenerList, l -> l.notesChanged(e));
        }
    }


    /**
     * adds a listener to the proof
     *
     * @param listener the ProofTreeListener to be added
     */
    public synchronized void addProofTreeListener(ProofTreeListener listener) {
        synchronized (listenerList) {
            listenerList.add(listener);
        }
    }


    /**
     * removes a listener from the proof
     *
     * @param listener the ProofTreeListener to be removed
     */
    public synchronized void removeProofTreeListener(ProofTreeListener listener) {
        synchronized (listenerList) {
            listenerList.remove(listener);
        }
    }


    public synchronized boolean containsProofTreeListener(ProofTreeListener listener) {
        synchronized (listenerList) {
            return listenerList.contains(listener);
        }
    }


    /**
     * returns true if the given node is part of a Goal
     *
     * @return true if the given node is part of a Goal
     */
    public boolean isOpenGoal(Node node) {
        return getOpenGoal(node) != null;
    }


    /**
     * returns the goal that belongs to the given node or null if the node is an inner one
     *
     * @return the goal that belongs to the given node or null if the node is an inner one
     */
    public @Nullable Goal getOpenGoal(Node node) {
        for (final Goal result : openGoals) {
            if (result.node() == node) {
                return result;
            }
        }
        return null;
    }

    /**
     * @param node the Node which is checked for a corresponding closed goal
     * @return true if the goal that belongs to the given node is closed and false if not or if
     *         there is no such goal.
     */
    public boolean isClosedGoal(Node node) {
        return getClosedGoal(node) != null;
    }

    /**
     * Get the closed goal belonging to the given node if it exists.
     *
     * @param node the Node where a corresponding closed goal is searched
     * @return the closed goal that belongs to the given node or null if the node is an inner one or
     *         an open goal
     */
    public @Nullable Goal getClosedGoal(Node node) {
        for (final Goal result : closedGoals) {
            if (result.node() == node) {
                return result;
            }
        }
        return null;
    }

    /**
     * Get the goal (open or closed) belonging to the given node if it exists.
     *
     * @param node the Node where a corresponding goal is searched
     * @return the goal that belongs to the given node or null if the node is an inner one
     */
    public @Nullable Goal getGoal(Node node) {
        Goal g = getOpenGoal(node);
        if (g == null) {
            g = getClosedGoal(node);
        }
        return g;
    }

    /**
     * returns the list of goals of the subtree starting with node.
     *
     * @param node the Node where to start from
     * @return the list of goals of the subtree starting with node
     */

    public ImmutableList<Goal> getSubtreeGoals(Node node) {
        return getGoalsBelow(node, openGoals);
    }

    /**
     * Returns a list of all (closed) goals of the closed subtree pending from this node.
     *
     * @param node the root of the subtree
     * @return the closed goals in the subtree
     */
    public ImmutableList<Goal> getClosedSubtreeGoals(Node node) {
        return getGoalsBelow(node, closedGoals);
    }

    /**
     * Returns a list of all goals from the provided list that are associated to goals below
     * <code>node</code>
     *
     * @param node the root of the subtree
     * @param fromGoals the list of goals from which to select
     * @return the goals below node that are contained in <code>fromGoals</code>
     */
    private static ImmutableList<Goal> getGoalsBelow(Node node, ImmutableList<Goal> fromGoals) {
        ImmutableList<Goal> result = ImmutableList.nil();
        final Set<Node> leaves = Collections.newSetFromMap(new IdentityHashMap<>());
        leaves.addAll(node.getLeaves());
        for (final Goal goal : fromGoals) {
            if (leaves.remove(goal.node())) {
                result = result.prepend(goal);
            }
        }
        return result;
    }

    /**
     * get the list of goals of the subtree starting with node which are enabled.
     *
     * @param node the Node where to start from
     * @return the list of enabled goals of the subtree starting with node
     */
    public ImmutableList<Goal> getSubtreeEnabledGoals(Node node) {
        return filterEnabledGoals(getSubtreeGoals(node));
    }

    /**
     * returns true iff the given node is found in the proof tree
     *
     * @param node the Node to search for
     * @return true iff the given node is found in the proof tree
     */
    public boolean find(Node node) {
        if (root == null) {
            return false;
        }
        return root.find(node);
    }


    /**
     * retrieves number of nodes
     */
    public int countNodes() {
        return Objects.requireNonNull(root, "The proof does not have a root yet").countNodes();
    }

    /**
     * Returns the mode of the rule app indices of the goals of this proof.
     *
     * @return the mode of the rule app indices
     */
    public RuleAppIndexMode getRuleAppIndexMode() {
        return ruleAppIndexMode;
    }

    /**
     * Sets the mode of the rule app indices of the proof.
     * It returns a closeable that restores the previous mode, hence, this method should
     * only be called using the pattern {@code try(var mode = setRuleAppIndexMode())  ... }
     * Closing the last open scope resets <strong>always</strong> to the interactive mode.
     *
     * Precaution to enable always all rules in the GUI, no matter in which order
     * threads close the scope. In general it should never happen that two provers using a different
     * rule application index run at the same time.
     *
     * @param mode the mode of the rule app indices
     * @return the mode's scope
     */
    public AutoCloseable setRuleAppIndexMode(RuleAppIndexMode mode) {
        final RuleAppIndexMode previous = ruleAppIndexMode;
        openRuleAppIndexModeScopes.incrementAndGet();
        ruleAppIndexMode = mode;
        return () -> ruleAppIndexMode = openRuleAppIndexModeScopes.decrementAndGet() == 0
                ? RuleAppIndexMode.INTERACTIVE
                : previous;
    }

    /**
     * retrieves number of branches
     */
    public int countBranches() {
        return Objects.requireNonNull(root, "The proof does not have a root yet").countBranches();
    }

    /**
     * Retrieves a bunch of statistics to the proof tree. This implementation traverses the proof
     * tree only once. Statistics are not cached; don't call this method too often.
     */
    public Statistics getStatistics() {
        return new Statistics(this);
    }

    /**
     * toString
     */
    @Override
    public String toString() {
        StringBuilder result = new StringBuilder();
        result.append("Proof -- ");
        if (!"".equals(name.toString())) {
            result.append(name);
        } else {
            result.append("unnamed");
        }
        result.append("\nProoftree:\n");
        if (countNodes() < 50) {
            result.append(root);
        } else {
            result.append("<too large to include>");
        }
        return result.toString();
    }

    /**
     * Notifies every listener of an event, isolating the proof from a listener that throws. The
     * caller must hold the monitor of {@code listeners}.
     *
     * <p>
     * A failing <em>non-essential</em> listener (a pure observer) is logged and unregistered, and
     * the remaining listeners are still notified: its brokenness cannot corrupt the proof, so the
     * search continues unaffected.
     *
     * <p>
     * A failing {@link EssentialProofListener} is different: it is part of the proving machinery,
     * so its failure means the step that just fired this event may already have left the proof or a
     * goal inconsistent. Continuing to prove would build on a broken state. Such a failure instead
     * {@linkplain #markErroneous marks the proof erroneous} -- which cooperatively stops the
     * running search and blocks any new one -- while leaving the proof intact so it can still be
     * saved. The essential listener is <em>not</em> unregistered (dropping it would merely hide the
     * problem), and no further listeners are notified for this event.
     *
     * @param listeners the listeners to notify (a throwing non-essential listener is pruned)
     * @param notify the notification to deliver to each listener
     * @param <L> the listener type
     * @return the pruned (broken, unregistered) listeners; empty if none. Callers that notified a
     *         snapshot list must drop these from the live registration list themselves.
     */
    private <L> List<L> notifyListeners(List<L> listeners, Consumer<L> notify) {
        List<L> broken = null;
        for (L listener : listeners) {
            try {
                notify.accept(listener);
            } catch (Exception e) {
                if (listener instanceof EssentialProofListener) {
                    markErroneous(listener.getClass().getName(), e);
                    // The proof is now flagged; the prover will stop at its next check and no new
                    // search can start. Do not touch the remaining listeners for this event.
                    break;
                }
                LOGGER.error("proof listener {} threw while handling an event and will be "
                    + "unregistered to keep the proof consistent", listener.getClass().getName(),
                    e);
                if (broken == null) {
                    broken = new ArrayList<>();
                }
                broken.add(listener);
            }
        }
        if (broken != null) {
            listeners.removeAll(broken);
            return broken;
        }
        return List.of();
    }

    /**
     * @return whether this proof has been flagged as erroneous because an
     *         {@link EssentialProofListener} failed (see {@link #notifyListeners}). An erroneous
     *         proof stops its running search and refuses to start a new one, but may still be
     *         saved.
     */
    @Override
    public boolean isErroneous() {
        return erroneous;
    }

    /**
     * Flags this proof as {@linkplain #isErroneous() erroneous} after an essential-listener
     * failure. Only the first failure is logged.
     *
     * @param listenerName the failing listener's class name (for the log)
     * @param cause the throwable it raised
     */
    private void markErroneous(String listenerName, Throwable cause) {
        if (!erroneous) {
            erroneous = true;
            LOGGER.error("essential proof listener {} failed; the proof search is stopped and the "
                + "proof is marked erroneous (no further search possible). The proof can still be "
                + "saved for a later reload attempt.", listenerName, cause);
        }
    }

    /**
     * Flags this proof as {@linkplain #isErroneous() erroneous} after a failure.
     *
     * @param cause the throwable it raised
     */
    public void markErroneous(Throwable cause) {
        if (!erroneous) {
            erroneous = true;
            LOGGER.error("Failure that might have left proof in an inconsistent state happened.",
                cause);
        }
    }

    /**
     * fires the event that a rule has been applied
     */
    protected void fireRuleApplied(ProofEvent p_e) {
        synchronized (ruleAppListenerList) {
            notifyListeners(ruleAppListenerList, ral -> ral.ruleApplied(p_e));
        }
    }

    public void addRuleAppListener(@Nullable RuleAppListener p) {
        if (p == null) {
            return;
        }
        synchronized (ruleAppListenerList) {
            ruleAppListenerList.add(p);
        }
    }

    public void removeRuleAppListener(@Nullable RuleAppListener p) {
        if (p == null) {
            return;
        }
        synchronized (ruleAppListenerList) {
            ruleAppListenerList.remove(p);
        }
    }

    /**
     * Detaches every registered {@link ProofTreeListener} and {@link RuleAppListener} that is not
     * tagged {@link EssentialProofListener}, and returns a handle that re-attaches them when
     * closed.
     *
     * <p>
     * This is the foundation for safe automatic (and, later, multithreaded) proof search: pure
     * observers &mdash; caching, slicing, origin labels, GUI tree models, &hellip; &mdash; are
     * suspended for the duration of a run so that nothing unrelated to proving fires on a worker
     * thread or mutates shared state concurrently. Essential bookkeeping listeners keep running.
     * {@link ProofDisposedListener}s are untouched, as disposal is not part of a run.
     *
     * <p>
     * Intended use is a try-with-resources scope around the prover's run:
     *
     * <pre>
     * try (var ignored = proof.suspendNonEssentialListeners()) {
     *     prover.start(proof, goals, ...);
     * } // observers re-attached here; the caller then refreshes them from the final state
     * </pre>
     *
     * Suspended listeners are re-attached on {@link ListenerSuspension#close()}; their relative
     * firing order is not guaranteed to be preserved, which is sound because proof listeners are
     * mutually independent.
     *
     * @return a handle whose {@link ListenerSuspension#close()} restores the suspended listeners;
     *         restoration is idempotent
     */
    public ListenerSuspension suspendNonEssentialListeners() {
        return new ListenerSuspension();
    }

    /**
     * Handle returned by {@link Proof#suspendNonEssentialListeners()}. Closing it (idempotently)
     * re-attaches the listeners that were suspended.
     */
    public final class ListenerSuspension implements AutoCloseable {
        private final List<ProofTreeListener> suspendedTreeListeners = new ArrayList<>();
        private final List<RuleAppListener> suspendedRuleAppListeners = new ArrayList<>();
        /**
         * Distinct non-essential per-goal listeners (e.g. the GUI proof-tree model's goal listener,
         * which is attached to every open goal). Unlike the proof-level listener lists, these are
         * registered per goal and would otherwise fire on the worker threads during a parallel run
         * -- and touch EDT-only state. They are detached for the run's duration and re-attached on
         * {@link #close()}, to the <em>current</em> open goals (the goal set changes during the
         * run).
         */
        private final Set<GoalListener> suspendedGoalListeners =
            Collections.newSetFromMap(new IdentityHashMap<>());
        private boolean restored = false;
        /**
         * Whether the proof was already closed when the listeners were suspended. Used to decide on
         * {@link #close()} whether a {@code proofClosed} event was missed by the suspended
         * listeners.
         */
        private final boolean closedAtSuspension = closed();

        private ListenerSuspension() {
            synchronized (listenerList) {
                for (ProofTreeListener l : listenerList) {
                    if (!(l instanceof EssentialProofListener)) {
                        suspendedTreeListeners.add(l);
                    }
                }
                listenerList.removeAll(suspendedTreeListeners);
            }
            synchronized (ruleAppListenerList) {
                for (RuleAppListener l : ruleAppListenerList) {
                    if (!(l instanceof EssentialProofListener)) {
                        suspendedRuleAppListeners.add(l);
                    }
                }
                ruleAppListenerList.removeAll(suspendedRuleAppListeners);
            }
            // Detach non-essential goal listeners from every open goal. (Construction runs before
            // any worker starts, so the open-goal set and the goals' listener lists are stable
            // here.)
            for (Goal g : openGoals()) {
                for (GoalListener l : g.getGoalListeners()) {
                    if (!(l instanceof EssentialProofListener)) {
                        suspendedGoalListeners.add(l);
                    }
                }
            }
            for (Goal g : openGoals()) {
                for (GoalListener l : suspendedGoalListeners) {
                    g.removeGoalListener(l);
                }
            }
        }

        /** Re-attaches the suspended listeners. Idempotent: a second call does nothing. */
        @Override
        public void close() {
            if (restored) {
                return;
            }
            restored = true;
            synchronized (listenerList) {
                listenerList.addAll(suspendedTreeListeners);
            }
            synchronized (ruleAppListenerList) {
                ruleAppListenerList.addAll(suspendedRuleAppListeners);
            }
            // Re-attach to the goals that are open now (the run may have closed some and created
            // others); remove-then-add keeps it idempotent and avoids duplicates. The view itself
            // is
            // refreshed from the final state by the caller (the GUI's autoModeStopped handler
            // rebuilds
            // the modified subtrees on the EDT).
            for (Goal g : openGoals()) {
                for (GoalListener l : suspendedGoalListeners) {
                    g.removeGoalListener(l);
                    g.addGoalListener(l);
                }
            }
            // If the proof closed while its non-essential listeners were suspended, the proofClosed
            // event reached only the essential listeners; the suspended ones (e.g. the GUI's
            // "proof closed" notification, the task and goal views) missed it. Re-deliver it to
            // them now. This runs after the parallel run has joined all workers, so it is a single
            // delivery on one thread -- the same context in which proofClosed fires for the
            // single-threaded prover.
            if (!closedAtSuspension && !mutedProofCloseEvents && closed()) {
                ProofTreeEvent event = new ProofTreeEvent(Proof.this);
                // go through notifyListeners for the same per-listener exception isolation every
                // other proofClosed dispatch uses; a throwing GUI listener must not escape here and
                // abort the parallel run's winddown
                List<ProofTreeListener> broken =
                    notifyListeners(suspendedTreeListeners, l -> l.proofClosed(event));
                if (!broken.isEmpty()) {
                    // notifyListeners pruned them from the suspension snapshot, which is about to
                    // be discarded -- but they were already re-attached above, so unregister them
                    // from the live list as well.
                    synchronized (listenerList) {
                        listenerList.removeAll(broken);
                    }
                }
            }
        }
    }

    /**
     * Registers the given {@link ProofDisposedListener}.
     *
     * @param l The {@link ProofDisposedListener} to register.
     */
    public void addProofDisposedListener(@Nullable ProofDisposedListener l) {
        if (l != null) {
            proofDisposedListener.add(l);
        }
    }

    /**
     * Registers the given {@link ProofDisposedListener} to run before all previously registered
     * listeners.
     *
     * @param l The {@link ProofDisposedListener} to register.
     */
    public void addProofDisposedListenerFirst(@Nullable ProofDisposedListener l) {
        if (l != null) {
            proofDisposedListener.add(0, l);
        }
    }

    /**
     * Unregisters the given {@link ProofDisposedListener}.
     *
     * @param l The {@link ProofDisposedListener} to unregister.
     */
    public void removeProofDisposedListener(@Nullable ProofDisposedListener l) {
        if (l != null) {
            proofDisposedListener.remove(l);
        }
    }

    /**
     * Returns all registered {@link ProofDisposedListener}.
     *
     * @return All registered {@link ProofDisposedListener}.
     */
    public ProofDisposedListener[] getProofDisposedListeners() {
        return proofDisposedListener
                .toArray(new ProofDisposedListener[0]);
    }

    /**
     * Fires the event {@link ProofDisposedListener#proofDisposed(ProofDisposedEvent)} to all
     * listener.
     *
     * @param e The event to fire.
     */
    protected void fireProofDisposed(ProofDisposedEvent e) {
        ProofDisposedListener[] listener = getProofDisposedListeners();
        for (ProofDisposedListener l : listener) {
            l.proofDisposed(e);
        }
    }

    /**
     * Fires the event {@link ProofDisposedListener#proofDisposing(ProofDisposedEvent)} to all
     * listener.
     *
     * @param e The event to fire.
     */
    protected void fireProofDisposing(ProofDisposedEvent e) {
        ProofDisposedListener[] listener = getProofDisposedListeners();
        for (final ProofDisposedListener l : listener) {
            l.proofDisposing(e);
        }
    }

    public @Nullable InitConfig getInitConfig() {
        return initConfig;
    }

    /**
     * Returns the {@link Path} under which the {@link Proof} was saved the last time if available.
     *
     * @return The {@link Path} under which the {@link Proof} was saved the last time or
     *         {@code null} if not available.
     */
    public @Nullable Path getProofFile() {
        return proofFile;
    }

    /**
     * Sets the {@link Path} under which the {@link Proof} was saved the last time.
     *
     * @param proofFile The {@link Path} under which the {@link Proof} was saved the last time.
     */
    public void setProofFile(@Nullable Path proofFile) {
        this.proofFile = proofFile;
    }

    /**
     * @return the current profile's factory for the active strategy, or the default factory if
     *         there is no active strategy.
     * @see Profile#getStrategyFactory(Name)
     * @see #getActiveStrategy()
     *      <p>
     *      The active strategy is fetched once; the dereference of the (nullable) active strategy
     *      for
     *      its name is suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:dereference.of.nullable")
    public StrategyFactory getActiveStrategyFactory() {
        Name activeStrategyName = getActiveStrategy() != null ? getActiveStrategy().name() : null;
        return Objects.requireNonNull(activeStrategyName != null
                ? getServices().getProfile().getStrategyFactory(activeStrategyName)
                : getServices().getProfile().getDefaultStrategyFactory(),
            "The profile provides no strategy factory");
    }

    /**
     * Retrieves a user-defined data.
     *
     * @param service the class for which the data were registered
     * @param <T> any class
     * @return null or the previous data
     * @see #register(Object, Class)
     */
    public <T> @Nullable T lookup(Class<T> service) {
        try {
            if (userData == null) {
                return null;
            }
            return userData.get(service);
        } catch (IllegalStateException ignored) {
            return null;
        }
    }

    /**
     * Register a user-defined data in this node info.
     *
     * @param obj an object to be registered
     * @param service the key under it should be registered
     * @param <T> type of the object to register
     */
    public <T> void register(T obj, Class<T> service) {
        getUserData().register(obj, service);
    }

    /**
     * Remove a previous registered user-defined data.
     *
     * @param obj registered object
     * @param service the key under which the data was registered
     * @param <T> type of the object to unregister
     */
    public <T> void deregister(T obj, Class<T> service) {
        if (userData != null) {
            userData.deregister(obj, service);
        }
    }

    /**
     * Get the associated lookup of user-defined data.
     *
     * @return the associated lookup
     */
    public Lookup getUserData() {
        if (userData == null) {
            userData = new Lookup();
        }
        return userData;
    }

    public void setMutedProofCloseEvents(boolean mutedProofCloseEvents) {
        this.mutedProofCloseEvents = mutedProofCloseEvents;
    }

    /**
     * For each branch closed by reference to another proof,
     * copy the relevant proof steps into this proof.
     *
     * @param referencedFrom filter, if not null copy only from that proof
     * @param callbackTotal callback that gets the total number of branches to complete
     * @param callbackBranch callback notified every time a branch has been copied
     */
    public void copyCachedGoals(Proof referencedFrom,
            @Nullable Consumer<Integer> callbackTotal,
            @Nullable Runnable callbackBranch) {
        // first, ensure that all cached goals are copied over
        List<Goal> goals = closedGoals().toList();
        List<Goal> todo = new ArrayList<>();
        for (Goal g : goals) {
            Node node = g.node();
            ClosedBy c = node.lookup(ClosedBy.class);
            if (c == null) {
                continue;
            }
            if (referencedFrom != null && referencedFrom != c.proof()) {
                continue;
            }
            todo.add(g);
        }
        if (callbackTotal != null) {
            callbackTotal.accept(todo.size());
        }
        for (Goal g : todo) {
            reOpenGoal(g);
            ClosedBy c = Objects.requireNonNull(g.node().lookup(ClosedBy.class),
                "Expected a proof-closing reference on the cached goal");
            g.node().deregister(c, ClosedBy.class);
            try {
                new CopyingProofReplayer(c.proof(), this).copy(c.node(), g, c.nodesToSkip());
            } catch (IntermediateProofReplayer.BuiltInConstructionException e) {
                throw new RuntimeException(e);
            }
            if (callbackBranch != null) {
                callbackBranch.run();
            }
        }
    }

    /// Persist symbols (sorts, functions, ...) to the given `ps`.
    /// There should be no need to write of [#header()].
    public void printSymbols(PrintWriter ps) {
    }

    /// The time when the {@link Proof} instance was created.
    public long getCreationTime() {
        return creationTime;
    }
}
