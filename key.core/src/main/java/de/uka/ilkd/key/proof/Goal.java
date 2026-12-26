/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.util.*;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.Consumer;
import java.util.function.Supplier;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.pp.NotationInfo;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.proofevent.NodeChangeJournal;
import de.uka.ilkd.key.proof.proofevent.RuleAppInfo;
import de.uka.ilkd.key.rule.AbstractExternalSolverRuleApp;
import de.uka.ilkd.key.rule.IBuiltInRuleApp;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.merge.MergeRule;
import de.uka.ilkd.key.strategy.QueueRuleApplicationManager;
import de.uka.ilkd.key.util.PerfScope;
import de.uka.ilkd.key.util.properties.MapProperties;

import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.Function;
import org.key_project.prover.indexing.FormulaTagManager;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.rules.RuleAbortException;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentChangeInfo;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.DelegationBasedRuleApplicationManager;
import org.key_project.prover.strategy.RuleApplicationManager;
import org.key_project.prover.strategy.Strategy;
import org.key_project.util.Properties;
import org.key_project.util.Properties.Property;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static org.key_project.prover.indexing.RuleAppIndexMode.INTERACTIVE;

/**
 * A proof is represented as a tree of nodes containing sequents. The initial proof consists of just
 * one node -- the root -- that has to be proved. Therefor it is divided up into several sub goals
 * and so on. A single goal is not divided into sub goals any longer if the contained sequent
 * becomes an axiom. A proof is closed if all leaves are closed. As the calculus works only on the
 * leaves of a tree, the goals are the additional information needed for the proof is only stored at
 * the leaves (saves memory) and not in the inner nodes. This class represents now a goal of the
 * proof, this means a leave whose sequent is not closed. It keeps track of all applied rule
 * applications on the branch and of the corresponding rule application index. Furthermore it offers
 * methods for setting back several proof steps. The sequent has to be changed using the methods of
 * Goal.
 */
@NullMarked
public final class Goal implements ProofGoal<Goal> {

    public static final AtomicLong PERF_APP_EXECUTE = new AtomicLong();
    public static final AtomicLong PERF_SET_SEQUENT = new AtomicLong();
    public static final AtomicLong PERF_UPDATE_TAG_MANAGER = new AtomicLong();
    public static final AtomicLong PERF_UPDATE_RULE_APP_INDEX = new AtomicLong();
    public static final AtomicLong PERF_UPDATE_LISTENERS = new AtomicLong();

    /**
     * If an application of a rule added some information for the strategy, then this information is
     * stored in this map.
     */
    private final Properties strategyInfos;
    private Node node;
    /**
     * all possible rule applications at this node are managed with this index
     */
    private final RuleAppIndex ruleAppIndex;
    /**
     * list of all applied rule applications at this branch
     */
    private ImmutableList<RuleApp> appliedRuleApps =
        ImmutableList.nil();
    /**
     * this object manages the tags for all formulas of the sequent
     */
    private FormulaTagManager tagManager;
    /**
     * the strategy object that determines automated application of rules
     */
    private @Nullable Strategy<Goal> goalStrategy = null;
    /**
     * This is the object which keeps book about all applicable rules.
     */
    private @Nullable RuleApplicationManager<Goal> ruleAppManager;
    /**
     * goal listeners
     */
    private List<GoalListener> listeners = new ArrayList<>(10);
    /**
     * a goal has been excluded from automatic rule application iff automatic == false
     */
    private boolean automatic = true;
    /**
     * Marks this goal as linked (-> {@link MergeRule})
     */
    private @Nullable Goal linkedGoal = null;
    /**
     * The namespaces local to this goal. This may evolve over time.
     */
    private NamespaceSet localNamespaces;

    /**
     * copy constructor
     *
     * <p>
     * The {@link #setRuleAppManager} call and the {@code RuleAppIndex}/{@code FormulaTagManager}
     * construction below operate on {@code this} (or values built from it) while the receiver is
     * still under initialization (EISOP initialization check); safe here because the strategy
     * manager only reacts to later events and the fields are not read during construction,
     * suppressed with a scoped key.
     */
    @SuppressWarnings({ "method.invocation.invalid", "argument.type.incompatible",
        "assignment.type.incompatible" })
    private Goal(Node node, RuleAppIndex ruleAppIndex,
            ImmutableList<RuleApp> appliedRuleApps,
            @Nullable FormulaTagManager tagManager, RuleApplicationManager<Goal> ruleAppManager,
            Properties strategyInfos, NamespaceSet localNamespace) {
        this.node = node;
        this.ruleAppIndex = ruleAppIndex.copy(this);
        this.appliedRuleApps = appliedRuleApps;
        this.tagManager = tagManager == null ? new FormulaTagManager(this) : tagManager;
        this.goalStrategy = null;
        this.strategyInfos = strategyInfos;
        setRuleAppManager(ruleAppManager);
        this.localNamespaces = localNamespace;
    }

    /**
     * creates a new goal referencing the given node
     *
     * <p>
     * The {@link #setRuleAppManager} call and the {@code RuleAppIndex}/{@code FormulaTagManager}
     * construction below operate on {@code this} (or values built from it) while the receiver is
     * still under initialization (EISOP initialization check); safe here because the strategy
     * manager only reacts to later events and the fields are not read during construction,
     * suppressed with a scoped key.
     */
    @SuppressWarnings({ "method.invocation.invalid", "argument.type.incompatible",
        "assignment.type.incompatible" })
    public Goal(Node node, TacletIndex tacletIndex, BuiltInRuleAppIndex builtInRuleAppIndex,
            Services services) {
        this.node = node;
        this.ruleAppIndex = new RuleAppIndex(tacletIndex, builtInRuleAppIndex, this, services);
        this.appliedRuleApps = ImmutableList.nil();
        this.goalStrategy = null;
        this.strategyInfos = new MapProperties();
        this.tagManager = new FormulaTagManager(this);
        setRuleAppManager(new QueueRuleApplicationManager());
        this.localNamespaces =
            node.proof().getServices().getNamespaces().copyWithParent().copyWithParent();
    }

    /**
     * Checks if the {@link Goal} has applicable rules.
     *
     * @param goal The {@link Goal} to check.
     * @return {@code true} has applicable rules, {@code false} no rules are applicable.
     */
    public static boolean hasApplicableRules(Goal goal) {
        return Objects.requireNonNull(goal.getRuleAppManager(),
            "The goal has no rule application manager").peekNext() != null;
    }

    /**
     * this object manages the tags for all formulas of the sequent
     */
    public FormulaTagManager getFormulaTagManager() {
        return tagManager;
    }

    /**
     * @return the strategy that determines automated rule applications for this goal
     */
    public Strategy<Goal> getGoalStrategy() {
        if (goalStrategy == null) {
            goalStrategy = proof().getActiveStrategy();
        }
        return Objects.requireNonNull(goalStrategy,
            "No strategy could be determined for this goal");
    }

    public void setGoalStrategy(Strategy<Goal> p_goalStrategy) {
        goalStrategy = p_goalStrategy;
        if (ruleAppManager != null) {
            ruleAppManager.clearCache();
        }
    }

    @Override
    public @Nullable RuleApplicationManager<Goal> getRuleAppManager() {
        return ruleAppManager;
    }

    /**
     * Associates this goal with a new rule application manager. Passing {@code null} detaches the
     * goal from any manager.
     * <p>
     * After the null-guard below, the flow refinement of the (nullable) manager field is reset by
     * the intervening index updates; the dereferences of the (nullable) manager field are
     * suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable",
        "argument.type.incompatible" })
    public void setRuleAppManager(@Nullable RuleApplicationManager<Goal> manager) {
        if (ruleAppManager != null) {
            ruleAppIndex.setNewRuleListener(null);
            // Detach the old manager from this goal. The parameter of setGoal is declared @NonNull
            // on org.key_project.prover.strategy.RuleApplicationManager (key.ncore.calculus), but
            // null is exactly its implemented "no goal" contract (see QueueRuleApplicationManager);
            // making the parameter @Nullable belongs to that module and is out of scope here.
            ruleAppManager.setGoal(null);
        }

        ruleAppManager = manager;

        if (ruleAppManager != null) {
            ruleAppIndex.setNewRuleListener(ruleAppManager);
            ruleAppManager.setGoal(this);
        }
    }

    /**
     * returns the referenced node
     */
    public Node node() {
        return node;
    }

    /**
     * returns the namespaces for this goal.
     *
     * @return an up-to-date non-null namespaces-set.
     */
    public NamespaceSet getLocalNamespaces() {
        return localNamespaces;
    }

    /**
     * adds the listener l to the list of goal listeners. Attention: A listener added to this goal
     * will be taken over when splitting into subgoals.
     *
     * @param l the GoalListener to be added
     */
    public void addGoalListener(GoalListener l) {
        listeners.add(l);
    }

    /**
     * removes the listener l from the list of goal listeners. Attention: The listener is just
     * removed from 'this' goal not from the other goals. (All goals can be accessed via proof
     * openGoals())
     *
     * @param l the GoalListener to be removed
     */
    public void removeGoalListener(GoalListener l) {
        listeners.remove(l);
    }

    /**
     * Returns a snapshot of the goal listeners currently registered on this goal. Used by
     * {@link Proof#suspendNonEssentialListeners()} to detach non-essential (e.g. GUI) goal
     * listeners
     * for the duration of a parallel run, so they do not fire on worker threads.
     *
     * @return a copy of this goal's registered {@link GoalListener}s
     */
    public List<GoalListener> getGoalListeners() {
        return new ArrayList<>(listeners);
    }

    /**
     * informs all goal listeners about a change of the sequent to reduce unnecessary object
     * creation the necessary information is passed to the listener as parameters and not through an
     * event object.
     */
    private void fireSequentChanged(SequentChangeInfo sci) {
        final long time = PerfScope.start();
        getFormulaTagManager().sequentChanged(sci, getTime());
        final long time1 = PerfScope.stop(PERF_UPDATE_TAG_MANAGER, time);
        ruleAppIndex.sequentChanged(sci);
        // Feed the change to the (possibly delegation-wrapped) queue manager so it can wake parked
        // assumes-bases on their matching round (see the parked field of
        // QueueRuleApplicationManager).
        RuleApplicationManager<Goal> m = ruleAppManager;
        while (m instanceof DelegationBasedRuleApplicationManager<Goal> d) {
            m = d.getDelegate();
        }
        if (m instanceof QueueRuleApplicationManager qm) {
            qm.sequentChanged(sci);
        }
        final long time2 = PerfScope.stop(PERF_UPDATE_RULE_APP_INDEX, time1);
        for (GoalListener listener : listeners) {
            listener.sequentChanged(this, sci);
        }
        PerfScope.stop(PERF_UPDATE_LISTENERS, time2);
    }

    private void fireGoalReplaced(Goal goal, Node parent, ImmutableList<Goal> newGoals) {
        for (GoalListener listener : listeners) {
            listener.goalReplaced(goal, parent, newGoals);
        }
    }

    private void fireAutomaticStateChanged(boolean oldAutomatic, boolean newAutomatic) {
        for (GoalListener listener : listeners) {
            listener.automaticStateChanged(this, oldAutomatic, newAutomatic);
        }
    }

    /**
     * set the node the goal is related to
     *
     * @param p_node the Node in the proof tree to which this goal refers to
     */
    private void setNode(Node p_node) {
        if (node().sequent() != p_node.sequent()) {
            node = p_node;
            tagManager = new FormulaTagManager(this);
        } else {
            node = p_node;
        }
    }

    /**
     * returns the index of possible rule applications at this node
     */
    public RuleAppIndex ruleAppIndex() {
        return ruleAppIndex;
    }

    /**
     * returns the Taclet index for this goal. This is just a shortcut to the Taclet index of the
     * RuleAppIndex
     *
     * @return the Taclet index assigned to this goal
     */
    public TacletIndex indexOfTaclets() {
        return ruleAppIndex.tacletIndex();
    }

    /**
     * returns set of rules applied at this branch
     *
     * @return IList<RuleApp> applied rule applications
     */
    public ImmutableList<RuleApp> appliedRuleApps() {
        return appliedRuleApps;
    }

    /**
     * @return the current time of this goal (which is just the number of applied rules)
     */
    public long getTime() {
        return appliedRuleApps().size();
    }

    /**
     * returns the proof the goal belongs to
     *
     * @return the Proof the goal belongs to
     */
    @Override
    public Proof proof() {
        return node().proof();
    }

    /**
     * returns the sequent of the node
     *
     * @return the Sequent to be proved
     */
    @Override
    public Sequent sequent() {
        return node().sequent();
    }

    /**
     * Checks if is an automatic goal.
     *
     * @return true, if is automatic
     */
    public boolean isAutomatic() {
        return automatic;
    }

    /**
     * Sets the automatic status of this goal.
     *
     * @param t the new status: true for automatic, false for interactive
     */
    public void setEnabled(boolean t) {
        boolean oldAutomatic = automatic;
        automatic = t;
        node().clearNameCache();
        fireAutomaticStateChanged(oldAutomatic, automatic);
    }

    /**
     * Checks if is this node is linked to another node (for example due to a {@link MergeRule}).
     *
     * @return true iff this goal is linked to another node.
     */
    public boolean isLinked() {
        return this.linkedGoal != null;
    }

    /**
     * Sets the node that this goal is linked to; also sets this for all parents.
     * <p>
     * TODO: Check whether it is problematic when multiple child nodes of a node are linked; in this
     * case, the linkedNode field would be overwritten.
     *
     * @param linkedGoal The goal that this goal is linked to; {@code null} clears the link.
     */
    public void setLinkedGoal(final @Nullable Goal linkedGoal) {
        this.linkedGoal = linkedGoal;
    }

    /**
     * sets the sequent of the node
     *
     * @param sci SequentChangeInfo containing the sequent to be set and describing the applied
     *        changes to the sequent of the node currently pointed to by this goal
     */
    public void setSequent(SequentChangeInfo sci) {
        assert sci.getOriginalSequent() == node().sequent();
        if (!sci.hasChanged()) {
            assert sci.sequent().equals(sci.getOriginalSequent());
            return;
        }
        node().setSequent(sci.sequent());
        node().getNodeInfo().setSequentChangeInfo(sci);
        final long time = PerfScope.start();
        // updates the index
        fireSequentChanged(sci);
        PerfScope.stop(PERF_SET_SEQUENT, time);
    }

    /**
     * adds a formula to the sequent before the given position and informs the rule application
     * index about this change
     *
     * @param cf the SequentFormula to be added
     * @param p PosInOccurrence encodes the position
     */
    public void addFormula(SequentFormula cf, PosInOccurrence p) {
        setSequent(sequent().addFormula(cf, p));
    }

    /**
     * adds a formula to the antecedent or succedent of a sequent. Either at its front or back and
     * informs the rule application index about this change
     *
     * @param cf the SequentFormula to be added
     * @param inAntec boolean true(false) if SequentFormula has to be added to antecedent
     *        (succedent)
     * @param first boolean true if at the front, if false then cf is added at the back
     */
    public void addFormula(SequentFormula cf, boolean inAntec,
            boolean first) {
        setSequent(sequent().addFormula(cf, inAntec, first));
    }

    /**
     * replaces a formula at the given position and informs the rule application index about this
     * change
     *
     * @param cf the SequentFormula replacing the old one
     * @param p the PosInOccurrence encoding the position
     */
    public void changeFormula(SequentFormula cf, PosInOccurrence p) {
        setSequent(sequent().changeFormula(cf, p));
    }

    /**
     * removes a formula at the given position from the sequent and informs the rule appliccation
     * index about this change
     *
     * @param p PosInOccurrence encodes the position
     */
    public void removeFormula(PosInOccurrence p) {
        setSequent(sequent().removeFormula(p));
    }

    /**
     * puts the NoPosTacletApp to the set of TacletApps at the node of the goal and to the current
     * RuleAppIndex.
     *
     * @param app the ITacletApp
     */
    public void addNoPosTacletApp(NoPosTacletApp app) {
        node().addNoPosTacletApp(app);
        ruleAppIndex.addNoPosTacletApp(app);
    }

    /**
     * creates a new ITacletApp and puts it to the set of TacletApps at the node of the goal and to
     * the current RuleAppIndex.
     *
     * @param rule the Taclet of the ITacletApp to create
     * @param insts the given instantiations of the ITacletApp to be created
     */
    public void addTaclet(Taclet rule, SVInstantiations insts, boolean isAxiom) {
        NoPosTacletApp tacletApp =
            NoPosTacletApp.createFixedNoPosTacletApp(rule, insts, proof().getServices());
        if (tacletApp != null) {
            addNoPosTacletApp(tacletApp);
            InitConfig initConfig = proof().getInitConfig();
            if (initConfig != null) { // do not break everything
                // because of ProofMgt
                final Node parent = node.parent();
                initConfig.registerRuleIntroducedAtNode(tacletApp,
                    parent != null ? parent : node, isAxiom);
            }
        }
    }

    /**
     * Rebuild all rule caches
     */
    public void clearAndDetachRuleAppIndex() {
        Objects.requireNonNull(getRuleAppManager(),
            "The goal has no rule application manager").clearCache();
        ruleAppIndex.clearAndDetachCache();
    }

    public void addProgramVariable(ProgramVariable pv) {
        localNamespaces.programVariables().addSafely(pv);
    }

    /**
     * clones the goal (with copy of tacletindex and ruleAppIndex).
     * <p>
     * The local symbols are reused. This is taken care of later.
     *
     * @param node the new Node to which the goal is attached
     * @return Object the clone
     */
    @SuppressWarnings("unchecked")
    public Goal clone(Node node) {
        final RuleApplicationManager<Goal> manager = Objects.requireNonNull(ruleAppManager,
            "Cannot clone a goal without a rule application manager");
        Goal clone;
        if (node.sequent() != this.node.sequent()) {
            clone = new Goal(node, ruleAppIndex, appliedRuleApps, null, ruleAppManager.copy(),
                strategyInfos.clone(), localNamespaces);
        } else {
            clone =
                new Goal(node, ruleAppIndex, appliedRuleApps, null, manager.copy(),
                    strategyInfos.clone(), localNamespaces);
        } else {
            clone = new Goal(node, ruleAppIndex, appliedRuleApps, getFormulaTagManager().copy(),
                manager.copy(), strategyInfos.clone(), localNamespaces);
        }
        clone.listeners = (List<GoalListener>) ((ArrayList<GoalListener>) listeners).clone();
        clone.automatic = this.automatic;
        return clone;
    }

    /**
     * like the clone method but returns right type
     *
     * @return Goal clone of this Goal
     * @throws CloneNotSupportedException
     */
    public Goal copy() throws CloneNotSupportedException {
        return (Goal) clone();
    }

    /**
     * puts a RuleApp to the list of the applied rule apps at this goal and stores it in the node of
     * the goal
     *
     * @param app the applied rule app
     */
    public void addAppliedRuleApp(RuleApp app) {
        // Last app first makes inserting and searching faster
        appliedRuleApps = appliedRuleApps.prepend(app);
        node().setAppliedRuleApp(app);
    }

    /**
     * PRECONDITION: appliedRuleApps.size () > 0
     */
    public void removeLastAppliedRuleApp() {
        appliedRuleApps = appliedRuleApps.tail();
        // node ().setAppliedRuleApp ( null );
    }

    /**
     * creates n new nodes as children of the referenced node and new n goals that have references
     * to these new nodes.
     *
     * @param n number of goals to create
     * @return the list of new created goals.
     */
    public ImmutableList<Goal> split(int n) {
        ImmutableList<Goal> goalList = ImmutableList.nil();

        final Node parent = node; // has to be stored because the node
        // of this goal will be replaced

        if (n == 1) {
            Node newNode = new Node(parent.proof(), parent.sequent(), parent);

            parent.add(newNode);
            this.setNode(newNode);
            goalList = goalList.prepend(this);
        } else if (n > 1) { // this would also work for n ==1 but the above avoids unnecessary
                            // creation of arrays
            Node[] newNode = new Node[n];

            for (int i = 0; i < n; i++) {
                // create new node and add to tree
                newNode[i] = new Node(parent.proof(), parent.sequent(), parent);
            }

            parent.addAll(newNode);

            this.setNode(newNode[0]);
            goalList = goalList.prepend(this);

            for (int i = 1; i < n; i++) {
                goalList = goalList.prepend(clone(newNode[i]));
            }
        }

        fireGoalReplaced(this, parent, goalList);

        return goalList;
    }

    /**
     * Creates new nodes as children of the referenced node and apply each given non-null goal
     * transformer to each proof.
     *
     * @return the list of new created goals, manipulated by funcs
     *         <p>
     *         The consumer list was filtered for non-null elements, but the checker does not refine
     *         the
     *         element type of the resulting list; the dereference of the (nullable) element is
     *         suppressed
     *         with a scoped key.
     */
    @SuppressWarnings("dereference.of.nullable")
    public ImmutableList<Goal> splitAndTransform(List<@Nullable Consumer<Goal>> funcs) {
        final var nonNullFuncs = funcs.stream().filter(Objects::nonNull).toList();
        var n = nonNullFuncs.size();
        var goals = split(n);
        for (int i = 0; i < n; i++) {
            nonNullFuncs.get(i).accept(goals.get(i));
        }
        return goals;
    }

    public void setBranchLabel(String s) {
        node.getNodeInfo().setBranchLabel(s);
    }

    /**
     * Sets the branch label lazily: {@code labelSupplier} is evaluated only when the label is first
     * read (display/save), keeping term stringification off the proof-search path.
     *
     * @param labelSupplier supplies the branch label on demand
     */
    public void setBranchLabel(Supplier<String> labelSupplier) {
        node.getNodeInfo().setBranchLabel(labelSupplier);
    }

    void pruneToParent() {
        setNode(Objects.requireNonNull(node().parent(),
            "Cannot prune to the parent of the proof root"));
        removeLastAppliedRuleApp();
        resetLocalSymbols();
    }

    /*
     * Set up the local namespaces table from the stored local symbols
     */
    private void resetLocalSymbols() {
        NamespaceSet newNS = proof().getServices().getNamespaces().copyWithParent();
        for (IProgramVariable pv : node.getLocalProgVars()) {
            newNS.programVariables().add(pv);
        }
        for (Function op : node.getLocalFunctions()) {
            newNS.functions().add(op);
        }

        localNamespaces = newNS.copyWithParent();
    }

    /**
     * Perform the provided rule application on this goal.
     * Returns the new goal(s), if any.
     * This will also populate a {@link RuleAppInfo} object and fire the corresponding event.
     * The state of the proof is also updated.
     *
     * @param ruleApp the rule app
     * @return new goal(s)
     * @throws RuleAbortException in case of an application failure
     * @throws IndexOutOfBoundsException in case of an application failure
     */
    @Override
    public ImmutableList<Goal> apply(final RuleApp ruleApp) {
        final PendingRuleAppImpl pending = computeRuleApp(ruleApp);
        return commitRuleApp(pending);
    }

    /**
     * The result of {@link #computeRuleApp(RuleApp)}: everything a rule application produced that
     * has not yet been committed to the (shared) proof. Created on the worker thread, consumed by
     * {@link #commitRuleApp(PendingRuleApp)}.
     */
    public static final class PendingRuleAppImpl implements ProofGoal.PendingRuleApp {
        private final RuleApp ruleApp;
        private final NodeChangeJournal journal;
        private final Node originalNode;
        private final ImmutableList<Goal> goalList;

        private PendingRuleAppImpl(RuleApp ruleApp, NodeChangeJournal journal, Node originalNode,
                ImmutableList<Goal> goalList) {
            this.ruleApp = ruleApp;
            this.journal = journal;
            this.originalNode = originalNode;
            this.goalList = goalList;
        }
    }

    /**
     * Compute phase of a rule application: run the rule executor (term construction, node
     * splitting) without touching shared proof state. Safe to run concurrently for distinct goals
     * &mdash; it
     * mutates only this goal's own node subtree, the atomic node counter and the thread-safe
     * strategy caches. The
     * {@link #commitRuleApp(PendingRuleApp)} step then performs the shared mutation under the
     * prover's commit lock. The plain {@link #apply(RuleApp)} runs the two back to back, so the
     * single-threaded behaviour is unchanged.
     *
     * @param p_ruleApp the rule application to perform
     * @return the pending application to be committed
     * @throws RuleAbortException in case of an application failure
     * @throws IndexOutOfBoundsException in case of an application failure
     */
    @Override
    public PendingRuleAppImpl computeRuleApp(final RuleApp p_ruleApp) {
        final RuleApp ruleApp = p_ruleApp instanceof TacletApp tacletApp
                ? tacletApp.createSkolemConstants(this)
                : p_ruleApp;
        final Proof proof = proof();
        final Node n = node;
        final NodeChangeJournal journal = new NodeChangeJournal(proof, this);

        final ImmutableList<Goal> goalList;
        final long time = PerfScope.start();
        java.util.Objects.requireNonNull(ruleApp).checkApplicability();
        addGoalListener(journal);
        ruleApp.registerSkolemConstants(localNamespaces.functions());
        addAppliedRuleApp(ruleApp);
        try {
            goalList = ruleApp.rule().<Goal>getExecutor().apply(this, ruleApp);
        } catch (RuleAbortException rae) {
            removeLastAppliedRuleApp();
            node().setAppliedRuleApp(null);
            // detach the journal: only the success path (via getRuleAppInfo) removes it, so an
            // aborted application would otherwise leak the listener (inherited by subgoals on
            // split)
            removeGoalListener(journal);
            proof.markErroneous(rae);
            throw rae;
        } catch (IndexOutOfBoundsException e) {
            removeLastAppliedRuleApp();
            node().setAppliedRuleApp(null);
            removeGoalListener(journal);
            proof.markErroneous(e);
            throw e;
        } finally {
            PerfScope.stop(PERF_APP_EXECUTE, time);
        }

        return new PendingRuleAppImpl(ruleApp, journal, n, goalList);
    }

    /**
     * Commit phase of a rule application: the shared-state mutation (proof-tree update,
     * name-recorder
     * stashing and the {@code ruleApplied} event). The parallel prover runs this under its commit
     * lock; the order of operations is identical to the original monolithic {@code apply}.
     *
     * @param pendingApp the result of {@link #computeRuleApp(RuleApp)}
     * @return the new goals
     */
    @Override
    public ImmutableList<Goal> commitRuleApp(final PendingRuleApp pendingApp) {
        final Proof proof = proof();
        final PendingRuleAppImpl pending = (PendingRuleAppImpl) pendingApp;
        final ImmutableList<Goal> goalList = pending.goalList;

        proof.getServices().saveNameRecorder(pending.originalNode);

        if (goalList.isEmpty()) {
            proof.closeGoal(this);
        } else {
            proof.replace(this, goalList);
            if (pending.ruleApp instanceof TacletApp tacletApp && tacletApp.taclet().closeGoal()
                    || pending.ruleApp instanceof AbstractExternalSolverRuleApp) {
                // the first new goal is the one to be closed
                proof.closeGoal(goalList.head());
            }
        }

        adaptNamespacesNewGoals(goalList);
        final RuleAppInfo ruleAppInfo = pending.journal.getRuleAppInfo(pending.ruleApp);
        proof.fireRuleApplied(new ProofEvent(proof, ruleAppInfo, goalList));
        return goalList;
    }

    public Services getOverlayServices() {
        return proof().getServices().getOverlay(getLocalNamespaces());
    }

    /*
     * When the new goals are created during splitting, their namespaces cannot be fixed yet as new
     * symbols may still be added; this finalizes them once the rule application has committed.
     *
     * The symbols introduced by this step are recorded in each new goal's node-local storage (which
     * accumulates down the branch, see {@link Node}, this is also what proof saving/reloading
     * uses), and
     * each goal's local namespaces are then rebuilt from the immutable shared base plus that
     * node-local storage: exactly the reconstruction resetLocalSymbols performs on pruning.
     * The shared proof namespace is never modified, so under the parallel prover the
     * workers' concurrent matching can read it lock-free; fresh names stay branch-locally unique by
     * construction (finding unused names searches the goal-local namespaces), global uniqueness is
     * not
     * required, sibling branches reuse names by design.
     */
    private void adaptNamespacesNewGoals(final ImmutableList<Goal> goalList) {
        // Only program variables and functions are harvested: these are the only namespace kinds
        // rules register in a goal's local namespaces (logical variables, in particular, are
        // registered proof-globally or occur only bound inside terms). A rule that registered a
        // symbol of another kind goal-locally would lose it in the rebuild below.
        Collection<IProgramVariable> newProgVars = localNamespaces.programVariables().elements();
        Collection<Function> newFunctions = localNamespaces.functions().elements();

        for (Goal goal : goalList) {
            goal.node().addLocalProgVars(newProgVars);
            goal.node().addLocalFunctions(newFunctions);
            goal.resetLocalSymbols();
        }
    }

    @Override
    public String toString() {
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), proof().getServices());
        lp.printSequent(node.sequent());
        return lp.result();
    }

    public <T> @Nullable T getStrategyInfo(Property<T> property) {
        return strategyInfos.get(property);
    }

    public <T> void addStrategyInfo(Property<T> property, T info,
            StrategyInfoUndoMethod undoMethod) {
        strategyInfos.put(property, info);
        node.addStrategyInfoUndoMethod(undoMethod);
    }

    public void undoStrategyInfoAdd(StrategyInfoUndoMethod undoMethod) {
        undoMethod.undo(strategyInfos);
    }

    /**
     * Update the local namespaces from a namespace set.
     * <p>
     * The parameter is copied and stored locally.
     *
     * @param ns a non-null set of namesspaces which applies to this goal.
     */
    public void makeLocalNamespacesFrom(NamespaceSet ns) {
        this.localNamespaces = ns.copyWithParent().copyWithParent();
    }

    public List<RuleApp> getAllBuiltInRuleApps() {
        final BuiltInRuleAppIndex index = ruleAppIndex().builtInRuleAppIndex();
        LinkedList<RuleApp> ruleApps = new LinkedList<>();
        for (SequentFormula sf : node().sequent().antecedent()) {
            ImmutableList<IBuiltInRuleApp> t =
                index.getBuiltInRule(this, new PosInOccurrence(sf, PosInTerm.getTopLevel(), true));
            t.forEach(ruleApps::add);
        }
        for (SequentFormula sf : node().sequent().succedent()) {
            ImmutableList<IBuiltInRuleApp> t =
                index.getBuiltInRule(this, new PosInOccurrence(sf, PosInTerm.getTopLevel(), false));
            t.forEach(ruleApps::add);
        }
        return ruleApps;
    }

    public List<TacletApp> getAllTacletApps(Services services) {
        RuleAppIndex index = ruleAppIndex();
        List<TacletApp> allApps = new LinkedList<>();
        TacletFilter filter = new TacletFilter() {
            @Override
            protected boolean filter(Taclet taclet) {
                return true;
            }
        };
        for (SequentFormula sf : node().sequent().antecedent()) {
            ImmutableList<TacletApp> tacletAppAtAndBelow = index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), true), services, INTERACTIVE);
            tacletAppAtAndBelow.forEach(allApps::add);
        }

        for (SequentFormula sf : node().sequent().succedent()) {
            ImmutableList<TacletApp> tacletAppAtAndBelow = index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), false), services, INTERACTIVE);
            tacletAppAtAndBelow.forEach(allApps::add);
        }
        return allApps;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public boolean isClosed() {
        return node.isClosed();
    }

}
