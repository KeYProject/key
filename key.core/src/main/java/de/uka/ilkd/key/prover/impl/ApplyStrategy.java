/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.impl;



import java.util.Objects;

import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.settings.StrategySettings;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.engine.*;
import org.key_project.prover.engine.impl.ApplyStrategyInfo;
import org.key_project.prover.engine.impl.DefaultProver;
import org.key_project.prover.engine.impl.DefaultTaskFinishedInfo;
import org.key_project.prover.engine.impl.DefaultTaskStartedInfo;
import org.key_project.prover.proof.ProofObject;
import org.key_project.prover.rules.RuleApp;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Applies rules in an automated fashion. The caller should ensure that the strategy runs in its own
 * thread
 * <a href="http://java.sun.com/products/jfc/tsc/articles/threads/threads2.html">Uses code by Hans
 * Muller and Kathy Walrath</a>
 *
 * @author Richard Bubel
 */
@NullMarked
public class ApplyStrategy extends DefaultProver<Goal> {
    public static final Logger LOGGER = LoggerFactory.getLogger(ApplyStrategy.class);

    /**
     * The default {@link GoalChooser} to choose goals to which rules are applied if the
     * {@link StrategySettings} of the proof provides no customized one.
     */
    private final GoalChooser<Goal> defaultGoalChooser;

    // Please create this object beforehand and re-use it.
    // Otherwise, the addition/removal of the InteractiveProofListener
    // can cause a ConcurrentModificationException during ongoing operation
    public ApplyStrategy(GoalChooser<Goal> defaultGoalChooser) {
        this.defaultGoalChooser = defaultGoalChooser;
    }

    private void init(Proof newProof, ImmutableList<Goal> goals, int maxSteps, long timeout,
            StopCondition<Goal> p_stopCondition, GoalChooser<Goal> chooser) {
        this.proof = newProof;
        maxApplications = maxSteps;
        this.timeout = timeout;
        countApplied = 0;
        closedGoals = 0;
        cancelled = false;
        stopCondition = p_stopCondition;

        assert p_stopCondition != null;
        goalChooser = chooser;
        assert goalChooser != null;
        goalChooser.init(newProof, goals);
        fireTaskStarted(
            new DefaultTaskStartedInfo(TaskStartedInfo.TaskKind.Strategy, PROCESSING_STRATEGY,
                p_stopCondition.getMaximalWork(maxSteps, timeout)));
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.prover.ProverCore#start(de.uka.ilkd.key.proof.Proof,
     * de.uka.ilkd.key.proof.Goal)
     */
    @Override
    public synchronized ApplyStrategyInfo<Goal> start(@NonNull ProofObject<Goal> proof,
            @NonNull Goal goal) {
        return start(proof, ImmutableList.<Goal>nil().prepend(goal));
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.prover.ProverCore#start(de.uka.ilkd.key.proof.Proof,
     * org.key_project.util.collection.ImmutableList)
     */
    @Override
    public synchronized ApplyStrategyInfo<Goal> start(ProofObject<Goal> proof,
            @NonNull ImmutableList<Goal> goals) {
        final ProofSettings settings = ((Proof) proof).getSettings();
        StrategySettings stratSet = settings.getStrategySettings();
        return start(proof, goals, stratSet);
    }

    /*
     * (non-Javadoc)
     *
     */
    private synchronized ApplyStrategyInfo<Goal> start(ProofObject<Goal> p_proof,
            ImmutableList<Goal> goals, StrategySettings strategySettings) {
        final Proof proof = (Proof) p_proof;
        int maxSteps = strategySettings.getMaxSteps();
        long timeout = strategySettings.getTimeout();

        boolean stopAtFirstNonCloseableGoal = StrategyProperties.STOPMODE_NONCLOSE.equals(
            proof.getSettings().getStrategySettings().getActiveStrategyProperties()
                    .getProperty(StrategyProperties.STOPMODE_OPTIONS_KEY));
        return start(proof, goals, maxSteps, timeout, stopAtFirstNonCloseableGoal);
    }

    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // legacy AST node may be
                                                                  // uninitialised; null means
                                                                  // absent
    private Proof proof() {
        return (Proof) proof;
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.prover.ProverCore#start(de.uka.ilkd.key.proof.Proof,
     * org.key_project.util.collection.ImmutableList, int, long, boolean)
     */
    @Override
    public synchronized ApplyStrategyInfo<Goal> start(@NonNull ProofObject<Goal> p_proof,
            @NonNull ImmutableList<Goal> goals,
            int maxSteps, long timeout, boolean stopAtFirstNonCloseableGoal) {
        final Proof proof = (Proof) p_proof;
        assert proof != null;

        this.stopAtFirstNonClosableGoal = stopAtFirstNonCloseableGoal;

        ProofTreeListener treeListener = prepareStrategy(proof, goals, maxSteps, timeout);
        ApplyStrategyInfo<Goal> result;
        try (var ignored =
            proof.setRuleAppIndexMode(java.util.Objects.requireNonNull(proof.getActiveStrategy())
                    .getRuleAppIndexMode())) {
            result = executeStrategy(treeListener);
        } catch (Exception e) { // should never be reached
            throw new RuntimeException(e);
        }
        finishStrategy(result);
        return result;
    }


    private ProofTreeListener prepareStrategy(Proof proof, ImmutableList<Goal> goals, int maxSteps,
            long timeout) {
        ProofTreeListener treeListener = new ProofTreeAdapter() {
            @Override
            public void proofGoalsAdded(ProofTreeEvent e) {
                Iterable<Goal> newGoals = e.getGoals();
                // Check for a closed goal ...
                if (!newGoals.iterator().hasNext()) {
                    // No new goals have been generated ...
                    closedGoals++;
                }
            }
        };
        proof.addProofTreeListener(treeListener);
        final StrategySettings strategySettings = proof.getSettings().getStrategySettings();
        init(proof, goals, maxSteps, timeout, strategySettings.getApplyStrategyStopCondition(),
            getGoalChooserForProof(proof));

        return treeListener;
    }

    private ApplyStrategyInfo<Goal> executeStrategy(ProofTreeListener treeListener) {
        assert proof() != null;

        ApplyStrategyInfo<Goal> result;
        try {
            result = doWork(Objects.requireNonNull(goalChooser),
                Objects.requireNonNull(stopCondition));
        } finally {
            proof().removeProofTreeListener(treeListener);
        }
        return result;
    }

    private void finishStrategy(ApplyStrategyInfo<Goal> result) {
        assert result != null; // CS
        proof().addAutoModeTime(result.getTime());
        fireTaskFinished(new DefaultTaskFinishedInfo(this, result, proof(), result.getTime(),
            result.getNumberOfAppliedRuleApps(), result.getNumberOfClosedGoals()));
    }

    /**
     * Returns the {@link GoalChooser} to use for the given {@link Proof}. This is the custom one
     * defined in the proof's {@link StrategySettings} or the default one of this
     * {@link ApplyStrategy#defaultGoalChooser} otherwise.
     *
     * @param proof The {@link Proof} for which an {@link GoalChooser} is required. May be
     *        {@code null} (a fresh prover that has not run yet, e.g. when {@link #clear()} resets
     *        it); the default goal chooser is returned in that case.
     * @return The {@link GoalChooser} to use. Never {@code null}.
     */
    private GoalChooser<Goal> getGoalChooserForProof(Proof proof) {
        GoalChooser<Goal> chooser = null;
        if (proof != null) {
            chooser = proof.getSettings().getStrategySettings().getCustomApplyStrategyGoalChooser();
        }
        return chooser != null ? chooser : defaultGoalChooser;
    }

    /// retrieves the next rule app to be applied on this goal
    ///
    /// @param goal the [Goal] currently being processed
    /// @return the next [RuleApp] to apply, or `null` if no rule is applicable
    @Override
    protected final @Nullable RuleApp nextRuleApp(Goal goal) {
        // Hack: built in rules may become applicable without BuiltInRuleAppIndex noticing---->
        final RuleApp app = super.nextRuleApp(goal);
        if (app == null) {
            goal.ruleAppIndex().scanBuiltInRules(goal);
            return java.util.Objects.requireNonNull(goal.getRuleAppManager()).next();
        }
        return app;
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.prover.ProverCore#clear()
     */
    @Override
    @SuppressWarnings({ "assignment.type.incompatible", "NullAway" })
    public void clear() {
        final GoalChooser<Goal> goalChooser = getGoalChooserForProof(proof());
        proof = null;
        if (goalChooser != null) {
            goalChooser.init(null, ImmutableList.nil());
        }
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.prover.ProverCore#hasBeenInterrupted()
     */
    @Override
    public boolean hasBeenInterrupted() {
        return cancelled;
    }
}
