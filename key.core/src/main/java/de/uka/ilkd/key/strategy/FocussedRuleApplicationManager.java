/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.util.Objects;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.strategy.feature.NonDuplicateAppModPositionFeature;

import org.key_project.prover.indexing.FormulaTag;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PIOPathIterator;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.DelegationBasedRuleApplicationManager;
import org.key_project.prover.strategy.RuleApplicationManager;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryFeature;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A rule app manager that ensures that rules are only applied to a certain subterm within the proof
 * (within a goal). The real work is delegated to a second manager (delegate pattern), this class
 * only filters rule applications
 */
@NullMarked
public class FocussedRuleApplicationManager
        implements DelegationBasedRuleApplicationManager<Goal> {

    private final RuleApplicationManager<Goal> delegate;
    public final QueueRuleApplicationManager rootManager;

    private final @Nullable FormulaTag focussedFormula;
    private final PosInOccurrence focussedSubterm;

    private @Nullable Goal goal;

    // Until <code>next</code> was called for the first time only rule
    // applications for the focussed formula are accepted, after that also
    // applications for other formulas. The idea is that then the rule index
    // caches are filled and further reported rules involve modified or new
    // formulas (this works at least for delegate
    // <code>QueueRuleApplicationManager</code>)
    private boolean onlyModifyFocussedFormula;

    private FocussedRuleApplicationManager(RuleApplicationManager<Goal> delegate,
            @Nullable Goal goal,
            @Nullable FormulaTag focussedFormula,
            PosInOccurrence focussedSubterm,
            boolean onlyModifyFocussedFormula) {
        this.delegate = delegate;
        this.rootManager =
            delegate instanceof QueueRuleApplicationManager ? (QueueRuleApplicationManager) delegate
                    : ((FocussedRuleApplicationManager) delegate).rootManager;
        this.focussedFormula = focussedFormula;
        this.focussedSubterm = focussedSubterm;
        this.goal = goal;
        this.onlyModifyFocussedFormula = onlyModifyFocussedFormula;
    }

    // the constructor only calls helper methods that fill its own caches; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "method.invocation.invalid" })
    public FocussedRuleApplicationManager(RuleApplicationManager<Goal> delegate, Goal goal,
            PosInOccurrence focussedSubterm) {
        this(delegate, goal, goal.getFormulaTagManager().getTagForPos(focussedSubterm.topLevel()),
            focussedSubterm, true);

        clearCache();
    }

    @Override
    public void clearCache() {
        delegate.clearCache();
    }

    @Override
    @SuppressWarnings("unchecked") // clone() returns Object; the clone is a Focussed...Manager
    public RuleApplicationManager<Goal> copy() {
        return (RuleApplicationManager<Goal>) clone();
    }

    @Override
    public Object clone() {
        return new FocussedRuleApplicationManager(delegate.copy(), null, focussedFormula,
            focussedSubterm, onlyModifyFocussedFormula);
    }

    @Override
    public RuleApp peekNext() {
        return delegate.peekNext();
    }

    @Override
    public @Nullable RuleApp next() {
        final RuleApp app = delegate.next();
        onlyModifyFocussedFormula = false;
        return app;
    }

    @Override
    public void setGoal(Goal p_goal) {
        goal = p_goal;
        delegate.setGoal(p_goal);
    }

    @Override
    public void ruleAdded(RuleApp rule, PosInOccurrence pos) {
        if (isRuleApplicationForFocussedFormula(rule, pos)) {
            delegate.ruleAdded(rule, pos);
        }
    }

    protected boolean isRuleApplicationForFocussedFormula(RuleApp rule,
            PosInOccurrence pos) {
        /*
         * filter the rule applications, only allow applications within the focussed subterm or to
         * other formulas that have been added after creation of the manager (we rely on the fact
         * that the caching rule indexes only report rules for modified added formulas anyway)
         */

        final PosInOccurrence focFormula = getPIOForFocussedSubterm();

        if (focFormula != null && pos != null) {
            if (isSameFormula(pos, focFormula)) {
                /*
                 * rule app within the focussed formula, but not within the focussed subterm
                 */
                return isBelow(focFormula, pos) && !NonDuplicateAppModPositionFeature.INSTANCE
                        .computeCost(rule, pos, Objects.requireNonNull(goal, "no goal set"),
                            new MutableState())
                        .equals(BinaryFeature.TOP_COST);
            } else {
                return !onlyModifyFocussedFormula;
            }
        } else {
            return !onlyModifyFocussedFormula;
        }
    }

    @Override
    public void rulesAdded(ImmutableList<? extends RuleApp> rules,
            PosInOccurrence pos) {
        ImmutableList<RuleApp> applicableRules = ImmutableList.nil();
        for (RuleApp r : rules) {
            if (isRuleApplicationForFocussedFormula(r, pos)) {
                applicableRules = applicableRules.prepend(r);
            }
        }

        delegate.rulesAdded(applicableRules, pos);
    }

    private boolean isSameFormula(PosInOccurrence pio1,
            PosInOccurrence pio2) {
        return pio2.isInAntec() == pio1.isInAntec()
                && pio2.sequentFormula().equals(pio1.sequentFormula());
    }

    private @Nullable PosInOccurrence getPIOForFocussedSubterm() {
        // getPosForTag tolerates a null tag (it answers "no such formula"); the tag is only absent
        // when no formula was found for the focused position at construction, in which case the
        // filter silently disables. The parameter is still declared @NonNull there.
        @SuppressWarnings({ "NullAway", "return.type.incompatible",
            "argument.type.incompatible" })
        final PosInOccurrence formula =
            Objects.requireNonNull(goal, "no goal set").getFormulaTagManager()
                    .getPosForTag(focussedFormula);

        if (formula == null) {
            return null;
        }

        return focussedSubterm.replaceSequentFormula(formula.sequentFormula());
    }

    private boolean isBelow(PosInOccurrence over,
            PosInOccurrence under) {
        final PIOPathIterator overIt = over.iterator();
        final PIOPathIterator underIt = under.iterator();

        while (true) {
            final int overChild = overIt.next();
            final int underChild = underIt.next();
            if (overChild == -1) {
                return true;
            }
            if (overChild != underChild) {
                return false;
            }
        }
    }

    @Override
    public RuleApplicationManager<Goal> getDelegate() {
        return delegate;
    }
}
