/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.impl;

import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.Proof.ListenerSuspension;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.settings.StrategySettings;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.engine.GoalChooser;
import org.key_project.prover.engine.StopCondition;
import org.key_project.prover.engine.TaskStartedInfo;
import org.key_project.prover.engine.impl.ApplyStrategyInfo;
import org.key_project.prover.engine.impl.DefaultTaskFinishedInfo;
import org.key_project.prover.engine.impl.DefaultTaskStartedInfo;
import org.key_project.prover.engine.impl.GoalScheduler;
import org.key_project.prover.engine.impl.ParallelProverCore;
import org.key_project.prover.proof.ProofObject;
import org.key_project.prover.rules.RuleApp;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Goal-level parallel prover: Proof-search is done in parallel where each worker is assigned
 * it own goal (exclusively) owned.
 * <p>
 * Enabled via the general settings (the prover-mode preference, also
 * toggled from the status-line indicator); the {@code -Dkey.prover.parallel} system property,
 * when set, transiently overrides that preference in either direction (see {@link #isEnabled()}).
 *
 * <p>
 * A fixed pool of worker threads (count from the settings, clamped to the available processors;
 * see {@link #effectiveWorkerCount()}): a {@link GoalScheduler} hands out open goals to the
 * workers; each worker applies rules to its goal and offers the resulting subgoals back to the
 * scheduler. The run finishes when the scheduler becomes quiescent (no goal available and none in
 * flight) or a stop condition fires. Non-proving listeners are suspended for the whole run.
 * Fresh names need no per-worker treatment, to find an unused name the goal-local
 * namespaces are searched, so a name is a pure function of the branch state, identical no matter
 * which worker processes the goal.
 *
 * <p>
 * <b>Concurrency model.</b> The per-goal rule step splits into a concurrent part and a serialized
 * part. Rule selection (matching + cost) and the rule executor ({@link Goal#computeRuleApp}) run in
 * parallel across workers; only the proof-tree commit ({@link Goal#commitRuleApp}) runs under a
 * single {@code commitLock}, so tree mutation stays mutually exclusive. The scheduler hand-off and
 * the run counters (which are atomic) stay outside the lock. Running the executor outside the lock
 * is what makes this faster than single-threaded; it is sound because the shared structures the
 * executor reaches through the {@link de.uka.ilkd.key.java.Services} (lazy type caches,
 * the specification repository, operator/parametric-function interning, built-in-rule instantiation
 * caches, NodeInfo/RuleJustificationInfo, the OneStepSimplifier, the shared taclet-index cache)
 * are thread-safe, and the above-mentioned fresh-name generation searches only the
 * goal-local namespaces of the owning worker's goal, never writing to the shared namespace.
 * The equivalence gate ({@code ProofEquivalenceTest}) and the real-proof
 * gate guard the whole design.
 *
 * <p>
 * <b>Limitation.</b> A custom goal chooser configured for a proof or profile applies only to the
 * single-threaded prover: the parallel engine schedules goals through its {@link GoalScheduler}
 * and does not consult the {@link GoalChooser} it is constructed with (the constructor keeps the
 * parameter for API symmetry with {@code ApplyStrategy}).
 */
public final class ParallelProver extends ParallelProverCore<Goal> {

    private static final Logger LOGGER = LoggerFactory.getLogger(ParallelProver.class);

    /** When {@code true}, the auto-prover selection point builds a {@link ParallelProver}. */
    public static final String PARALLEL_PROPERTY = "key.prover.parallel";
    /** Number of worker threads. */
    public static final String THREADS_PROPERTY = "key.prover.parallel.threads";

    /**
     * set containing the proofs on which currently a run with more than one thread is active.
     * It is at the moment a bit of a hack to deactivate the merge rule. Merging cannot be safely
     * used in a multithreaded environment at the moment, as it works on more than one goal
     * and would possibly cross worker boundaries.
     */
    private static final Set<ProofObject<?>> ACTIVE_MULTI_WORKER_PROOFS =
        ConcurrentHashMap.newKeySet();

    /**
     * Whether a goal-level parallel run with more than one worker is currently in progress on the
     * given proof.
     *
     * @param proof the proof to ask about
     * @return {@code true} iff a multi-worker parallel run is active on {@code proof}
     * @see de.uka.ilkd.key.rule.merge.MergeRule
     */
    public static boolean isMultiThreadedRunActive(ProofObject<?> proof) {
        return ACTIVE_MULTI_WORKER_PROOFS.contains(proof);
    }

    /**
     * Whether a goal-level parallel run with more than one worker is currently in progress on any
     * proof in this JVM. Prefer {@link #isMultiThreadedRunActive(ProofObject)} wherever a proof is
     * in reach -- this coarse variant exists for observers without one (e.g. tests polling for a
     * run to start).
     *
     * @return {@code true} iff at least one multi-worker parallel run is active
     */
    public static boolean isMultiThreadedRunActive() {
        return !ACTIVE_MULTI_WORKER_PROOFS.isEmpty();
    }

    /**
     * Marks a multi-worker run on the given proof as active until the returned handle is closed.
     * Exposed for the prover's own run scope and for tests of the rules that gate on
     * {@link #isMultiThreadedRunActive(ProofObject)}.
     *
     * @param proof the proof the run works on
     * @return a {@link RunScope} that clears the marker on close
     */
    public static RunScope enterMultiThreadedRun(ProofObject<?> proof) {
        ACTIVE_MULTI_WORKER_PROOFS.add(proof);
        return () -> {
            ACTIVE_MULTI_WORKER_PROOFS.remove(proof);
        };
    }

    /**
     * @param goalChooser kept for API symmetry with {@link ApplyStrategy}; the parallel engine uses
     *        a {@link GoalScheduler} for goal selection rather than this chooser
     */
    public ParallelProver(GoalChooser<Goal> goalChooser) {
        super(resolveWorkerCount());
        this.goalChooser = goalChooser;
    }

    /**
     * Whether the parallel prover is selected. The system property {@link #PARALLEL_PROPERTY}, when
     * set, overrides the user setting (so tests, benchmarks and the CLI can pin a mode regardless
     * of
     * the persisted preference); otherwise the {@link GeneralSettings#isParallelProverEnabled()
     * setting} decides.
     */
    public static boolean isEnabled() {
        String property = System.getProperty(PARALLEL_PROPERTY);
        if (property != null) {
            return Boolean.parseBoolean(property);
        }
        return generalSettings().isParallelProverEnabled();
    }

    /**
     * The number of workers a run started now would use. As with {@link #isEnabled()}, the
     * {@link #THREADS_PROPERTY} overrides the setting (and is honoured exactly, allowing the
     * over-subscription the stress tests rely on); the setting-derived count is clamped to the
     * available processors. Exposed so tests can assert that a "multi-worker" run really is
     * multi-worker rather than having silently degraded to a single worker.
     *
     * @return the effective worker count for the current settings / system properties
     */
    public static int effectiveWorkerCount() {
        return resolveWorkerCount();
    }

    private static int resolveWorkerCount() {
        String property = System.getProperty(THREADS_PROPERTY);
        if (property != null) {
            try {
                // any positive thread count set by the system property
                // is accepted
                return Math.max(1, Integer.parseInt(property));
            } catch (NumberFormatException e) {
                return 1;
            }
        }
        // thread counts provided via setting are capped at number of CPU cores
        int configured = generalSettings().getParallelProverThreadCount();
        return Math.clamp(configured, 1, Runtime.getRuntime().availableProcessors());
    }

    private static GeneralSettings generalSettings() {
        return ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
    }

    /// retrieves the next rule app to be applied on this goal
    ///
    /// @param goal the [Goal] currently being processed
    /// @return the next [RuleApp] to apply, or `null` if no rule is applicable
    @Override
    protected final @Nullable RuleApp nextRuleApp(Goal goal) {
        // Hack: built in rules may become applicable without BuiltInRuleAppIndex noticing---->
        RuleApp app = super.nextRuleApp(goal);
        if (app == null) {
            goal.ruleAppIndex().scanBuiltInRules(goal);
            app = goal.getRuleAppManager().next();
        }
        return app;
    }

    @Override
    public ApplyStrategyInfo<Goal> start(ProofObject<Goal> proof, Goal goal) {
        return start(proof, ImmutableList.<Goal>nil().prepend(goal));
    }

    @Override
    public ApplyStrategyInfo<Goal> start(ProofObject<Goal> p_proof, ImmutableList<Goal> goals) {
        final Proof proof = (Proof) p_proof;
        ProofSettings settings = proof.getSettings();
        return start(proof, goals, settings.getStrategySettings());
    }

    private ApplyStrategyInfo<Goal> start(Proof proof, ImmutableList<Goal> goals,
            StrategySettings strategySettings) {
        int maxSteps = strategySettings.getMaxSteps();
        long timeout = strategySettings.getTimeout();
        boolean stopAtFirstNonCloseableGoal = proof.getSettings().getStrategySettings()
                .getActiveStrategyProperties().getProperty(StrategyProperties.STOPMODE_OPTIONS_KEY)
                .equals(StrategyProperties.STOPMODE_NONCLOSE);
        return start(proof, goals, maxSteps, timeout, stopAtFirstNonCloseableGoal);
    }

    // synchronized on 'this' for the whole run, mirroring DefaultProver.doWork: the GUI's
    // AutoModeWorker.done() waits for the run to finish via synchronized(applyStrategy) before it
    // clears the prover, so without this the Stop button could null the proof and read a
    // not-yet-set result while workers were still winding down. The workers never take this monitor
    // (progress
    // is no longer fired per step, see processStep), so holding it for the run cannot deadlock
    // them.
    @Override
    public synchronized ApplyStrategyInfo<Goal> start(ProofObject<Goal> proof,
            ImmutableList<Goal> goals,
            int maxSteps,
            long timeout, boolean stopAtFirstNonCloseableGoal) {
        return run(proof, goals, maxSteps, timeout, stopAtFirstNonCloseableGoal, 0);
    }

    /**
     * Runs the workers over {@code goals} and reports the outcome
     *
     * @param p_proof the proof the goals belong too
     * @param goals the goals to
     * @param maxSteps the run-wide limit on rule applications
     * @param perTaskSteps the budget each goal is assigned, or {@code 0} when the
     *        step budget applies to all as a whole
     */
    private ApplyStrategyInfo<Goal> run(ProofObject<Goal> p_proof, ImmutableList<Goal> goals,
            int maxSteps,
            long timeout, boolean stopAtFirstNonCloseableGoal, int perTaskSteps) {
        final Proof proof = (Proof) p_proof;
        assert proof != null;
        final StopCondition<Goal> stopCond =
            proof.getSettings().getStrategySettings().getApplyStrategyStopCondition();
        initializeProverRun(proof, maxSteps, timeout, stopAtFirstNonCloseableGoal, stopCond);

        fireTaskStarted(new DefaultTaskStartedInfo(TaskStartedInfo.TaskKind.Strategy,
            PROCESSING_STRATEGY, -1));

        final ApplyStrategyInfo<Goal> result;
        try (var ignored =
            proof.setRuleAppIndexMode(proof.getActiveStrategy().getRuleAppIndexMode())) {
            // pass only enabled goals to scheduler (works only as long as goals cannot be disabled
            // during an automatic prover run, otherwise claimNext needs to be changed)
            final ImmutableList<Goal> enabledGoals = goals.filter(Goal::isAutomatic);
            result = runParallel(enabledGoals, perTaskSteps);
        } catch (Exception e) { // should never be reached
            throw new RuntimeException(e);
        }

        proof.addAutoModeTime(result.getTime());
        fireTaskFinished(new DefaultTaskFinishedInfo(this, result, proof, result.getTime(),
            result.getNumberOfAppliedRuleApps(), result.getNumberOfClosedGoals()));

        return result;
    }

    /// Starts a proof search for a list of goals, each goal is treated as its own task with its own
    /// step count, timeout is global for all tasks
    ///
    /// @param proof The [ProofObject] representing the proof instance.
    /// @param goals An [ImmutableList] of [Goal] objects to prove.
    /// @param maxSteps The maximum number of rule applications to perform per goal task.
    /// @param timeout The maximum duration (in milliseconds) to perform the proof search (global
    /// over all tasks).
    /// @return An [ApplyStrategyInfo] object containing information about the performed
    /// work, such as the number of rules applied.
    @Override
    public synchronized ApplyStrategyInfo<Goal> startEach(ProofObject<Goal> proof,
            ImmutableList<Goal> goals, int maxSteps, long timeout) {
        // Tasks never stop the run: a task that runs out of budget or of rules leaves its goals
        return run(proof, goals, Integer.MAX_VALUE, timeout, false, maxSteps);
    }

    /**
     * Enters the multi-worker run scope: while more than one worker runs, register this proof as
     * having an active multi-threaded run (so rules not yet safe under concurrency, e.g.
     * MergeRule, disable themselves on this proof -- other proofs in the JVM are unaffected) and
     * seal the Java type model (no new type may be registered while workers prove
     * concurrently; types are pre-registered at load time, so a stray lazy registration now fails
     * fast instead of racing the shared model). The returned scope reverses both on close. If
     * sealing throws, the active-run marker is released before propagating, so it never leaks.
     *
     * @return a scope reversing the markers on close; a no-op scope for a single-worker run
     */
    protected RunScope enterWorkerScope() {
        final ListenerSuspension suspension = ((Proof) proof).suspendNonEssentialListeners();
        final RunScope marker = getWorkerCount() >= 2 ? enterMultiThreadedRun(proof) : () -> {
        };
        try {
            final JavaInfo javaInfo = proof().getServices().getJavaInfo();
            // Materialise the default execution context on this proof's (fresh) JavaInfo before
            // sealing, so the matcher reads it instead of registering it during the run.
            javaInfo.getDefaultExecutionContext();
            javaInfo.sealTypeRegistration();
            return () -> {
                javaInfo.unsealTypeRegistration();
                marker.close();
                suspension.close();
            };
        } catch (Throwable t) {
            marker.close();
            throw t;
        }
    }

    @Override
    public synchronized void clear() {
        proof = null;
        if (goalChooser != null) {
            goalChooser.init(null, ImmutableList.nil());
        }
    }

    @Override
    public boolean hasBeenInterrupted() {
        return cancelled;
    }

    private Proof proof() {
        return (Proof) proof;
    }
}
