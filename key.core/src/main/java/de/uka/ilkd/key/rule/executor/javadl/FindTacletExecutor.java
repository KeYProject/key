/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.executor.javadl;

import java.util.Iterator;
import java.util.Objects;
import java.util.concurrent.atomic.AtomicLong;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.label.TermLabelManager;
import de.uka.ilkd.key.logic.label.TermLabelState;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.util.PerfScope;

import org.key_project.logic.PosInTerm;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.*;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


@NullMarked
public abstract class FindTacletExecutor extends TacletExecutor {
    public static final AtomicLong PERF_APPLY = new AtomicLong();
    public static final AtomicLong PERF_SET_SEQUENT = new AtomicLong();
    public static final AtomicLong PERF_TERM_LABELS = new AtomicLong();

    protected FindTacletExecutor(Taclet taclet) {
        super(taclet);
    }


    /**
     * applies the {@code replacewith}-expression of taclet goal descriptions
     *
     * @param gt the {@link TacletGoalTemplate} used to get the taclet's
     *        {@code replacewith}-expression
     * @param termLabelState The {@link TermLabelState} of the current rule application.
     * @param currentSequent the {@link SequentChangeInfo} which is the current (intermediate)
     *        result of applying the taclet
     * @param posOfFind the {@link PosInOccurrence} belonging to the find expression
     * @param matchCond the {@link MatchResultInfo} with all required instantiations
     * @param goal the {@link Goal} on which the taclet is applied
     * @param ruleApp the {@link TacletApp} describing the current ongoing taclet application
     * @param services the {@link Services} encapsulating all Java model information
     */
    protected abstract void applyReplacewith(TacletGoalTemplate gt, TermLabelState termLabelState,
            SequentChangeInfo currentSequent,
            PosInOccurrence posOfFind, MatchResultInfo matchCond,
            Goal goal, TacletApp ruleApp, Services services);


    /**
     * applies the {@code add}-expressions of taclet goal descriptions
     *
     * @param add the {@link Sequent} with the uninstantiated {@link SequentFormula}'s to be added
     *        to the goal's sequent
     * @param termLabelState The {@link TermLabelState} of the current rule application.
     * @param currentSequent the {@link SequentChangeInfo} which is the current (intermediate)
     *        result of applying the taclet
     * @param whereToAdd the {@link PosInOccurrence} where to add the sequent or {@code null} if it
     *        should just be added to the head of the sequent (otherwise it will be tried to add the
     *        new formulas close to that position)
     * @param posOfFind the {@link PosInOccurrence} providing the position information where the
     *        match took place
     * @param matchCond the {@link MatchResultInfo} with all required instantiations
     * @param goal the Goal where the taclet is applied to
     * @param ruleApp the {@link TacletApp} describing the current ongoing taclet application
     * @param services the {@link Services} encapsulating all Java model information
     */
    protected abstract void applyAdd(Sequent add, TermLabelState termLabelState,
            SequentChangeInfo currentSequent,
            @Nullable PosInOccurrence whereToAdd,
            PosInOccurrence posOfFind,
            MatchResultInfo matchCond, Goal goal,
            TacletApp ruleApp, Services services);



    /**
     * the rule is applied on the given goal using the information of rule application.
     *
     * @param goal the goal that the rule application should refer to.
     * @param ruleApp the taclet application that is executed.
     */
    // The label refactoring and branch-label calls take optional hint/tacletTerm/name arguments
    // that are deliberately absent at the call sites below, though their parameters are declared
    // @NonNull; the receivers tolerate the absent values.
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    @Override
    public final ImmutableList<Goal> apply(Goal goal, RuleApp ruleApp) {
        final TermLabelState termLabelState = new TermLabelState();
        var services = goal.getOverlayServices();
        // Number without the if-goal eventually needed
        final int numberOfNewGoals = taclet.goalTemplates().size();

        final TacletApp tacletApp = (TacletApp) ruleApp;
        final MatchResultInfo mc = tacletApp.matchConditions();

        // checkAssumesGoals itself null-checks its list of assumes instantiations; a taclet
        // without an assumes sequent contributes no instantiations.
        @SuppressWarnings("NullAway")
        final ImmutableList<SequentChangeInfo> newSequentsForGoals =
            checkAssumesGoals(goal, tacletApp.assumesFormulaInstantiations(), mc, numberOfNewGoals);

        final ImmutableList<Goal> newGoals = goal.split(newSequentsForGoals.size());

        final Iterator<Goal> goalIt = newGoals.iterator();
        final Iterator<SequentChangeInfo> newSequentsIt =
            newSequentsForGoals.iterator();
        // A complete find-taclet application always has a position
        // (see {@link TacletApp#complete()}).
        final PosInOccurrence pio = Objects.requireNonNull(tacletApp.posInOccurrence(),
            "taclet application has no position to apply to");

        for (var gt : taclet.goalTemplates()) {
            final Goal currentGoal = goalIt.next();
            final SequentChangeInfo currentSequent = newSequentsIt.next();

            final long timeApply = PerfScope.start();
            applyReplacewith(gt, termLabelState, currentSequent, pio, mc,
                currentGoal, tacletApp, services);

            /*
             * update position information, as original formula may no longer be in the current
             * sequent
             */
            final PosInOccurrence posWhereToAdd =
                updatePositionInformation(tacletApp, gt, currentSequent);

            applyAdd(gt.sequent(), termLabelState, currentSequent, posWhereToAdd, pio,
                mc, goal, tacletApp, services);

            applyAddrule(gt.rules(), currentGoal, services, mc);

            // using position of find here as an eventual program of the subterm needs to be
            // found; this is taken directly from the posinoccurrence and not searched for
            // in the new sequent
            applyAddProgVars(gt.addedProgVars(), currentSequent, currentGoal,
                pio, services, mc);
            PerfScope.stop(PERF_APPLY, timeApply);

            final long timeMergeLabels = PerfScope.start();
            TermLabelManager.mergeLabels(currentSequent, services);
            PerfScope.stop(PERF_TERM_LABELS, timeMergeLabels);

            final long timeSetSequent = PerfScope.start();
            currentGoal.setSequent(currentSequent);
            PerfScope.stop(PERF_SET_SEQUENT, timeSetSequent);

            // Goal templates without an explicit name keep a null branch label, which
            // NodeInfo.setBranchLabel accepts.
            currentGoal.setBranchLabel(gt.name());

            final long timeRefactorLabels = PerfScope.start();
            // The trailing hint/tacletTerm arguments are optional for this refactoring and are
            // deliberately not provided here.
            TermLabelManager.refactorSequent(termLabelState, services, pio,
                tacletApp.rule(), currentGoal, null, null);
            PerfScope.stop(PERF_TERM_LABELS, timeRefactorLabels);
        }

        // in case the assumes sequent of the taclet did not
        // already occur in the goal sequent, we had to perform a cut
        // in this loop we make sure to assign the cut goal its correct
        // sequent
        while (newSequentsIt.hasNext()) {
            final Goal nextGoal = goalIt.next();
            nextGoal.setSequent(newSequentsIt.next());
            // The trailing hint/tacletTerm arguments are optional for this refactoring and are
            // deliberately not provided here.
            TermLabelManager.refactorGoal(termLabelState, services, pio,
                tacletApp.rule(), nextGoal, null, null);
        }

        assert !goalIt.hasNext();

        return newGoals;
    }


    /**
     * creates a new position information object, describing where to add the formulas or
     * {@code null} if it should just be added to the beginning
     *
     * @param goal the goal the rule is applied to
     * @param ruleApp the rule application to perform
     * @return the PosInOccurrence object describing where to add the formula
     */
    @Override
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    public ImmutableList<SequentChangeInfo> getResultSequentChanges(Goal goal, RuleApp ruleApp) {
        final TermLabelState termLabelState = new TermLabelState();
        final Services services = goal.getOverlayServices();
        final TacletApp tacletApp = (TacletApp) ruleApp;
        final MatchResultInfo mc = tacletApp.matchConditions();

        // checkAssumesGoals itself null-checks its list of assumes instantiations; a taclet
        // without an assumes sequent contributes no instantiations.
        @SuppressWarnings("NullAway")
        final ImmutableList<SequentChangeInfo> newSequentsForGoals = checkAssumesGoals(goal,
            tacletApp.assumesFormulaInstantiations(), mc, taclet.goalTemplates().size());

        ImmutableList<SequentChangeInfo> result = ImmutableList.nil();
        final Iterator<SequentChangeInfo> it = newSequentsForGoals.iterator();
        // A complete find-taclet application always has a position
        // (see {@link TacletApp#complete()}).
        final PosInOccurrence pio = Objects.requireNonNull(tacletApp.posInOccurrence(),
            "taclet application has no position to apply to");
        for (var gt : taclet.goalTemplates()) {
            final SequentChangeInfo currentSequent = it.next();
            applyReplacewith(gt, termLabelState, currentSequent, pio, mc,
                goal, tacletApp, services);
            final PosInOccurrence posWhereToAdd =
                updatePositionInformation(tacletApp, gt, currentSequent);
            applyAdd(gt.sequent(), termLabelState, currentSequent, posWhereToAdd, pio,
                mc, goal, tacletApp, services);
            TermLabelManager.mergeLabels(currentSequent, services);
            result = result.append(currentSequent);
        }
        while (it.hasNext()) {
            result = result.append(it.next());
        }
        return result;
    }

    private @Nullable PosInOccurrence updatePositionInformation(
            TacletApp tacletApp, TacletGoalTemplate gt,
            SequentChangeInfo currentSequent) {
        PosInOccurrence result = tacletApp.posInOccurrence();

        if (result != null && gt.replaceWithExpressionAsObject() != null) {
            final boolean inAntec = result.isInAntec();
            final ImmutableList<FormulaChangeInfo> modifiedFormulas =
                currentSequent.modifiedFormulas(inAntec);
            if (modifiedFormulas != null && !modifiedFormulas.isEmpty()) {
                // add it close to the modified formula
                final FormulaChangeInfo head = modifiedFormulas.head();
                result =
                    new PosInOccurrence(head.newFormula(), PosInTerm.getTopLevel(), inAntec);
            } else {
                // just add it
                result = null;
            }
        }
        return result;
    }
}
