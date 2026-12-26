/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.executor.javadl;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.label.TermLabelState;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.SuccTaclet;
import de.uka.ilkd.key.rule.Taclet.TacletLabelHint;
import de.uka.ilkd.key.rule.Taclet.TacletLabelHint.TacletOperation;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.tacletbuilder.AntecSuccTacletGoalTemplate;

import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentChangeInfo;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class SuccTacletExecutor extends FindTacletExecutor {

    public SuccTacletExecutor(SuccTaclet taclet) {
        super(taclet);
    }

    /**
     * {@inheritDoc}
     */
    // The base addToAntec/addToSucc document a "null for head" position; the calls below pass
    // {@code null} or the (possibly absent) whereToAdd position deliberately, although the base
    // parameters are declared @NonNull.
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    @Override
    protected void applyReplacewith(TacletGoalTemplate gt, TermLabelState termLabelState,
            SequentChangeInfo currentSequent,
            PosInOccurrence posOfFind,
            MatchResultInfo matchCond,
            Goal goal, TacletApp ruleApp, Services services) {
        if (gt instanceof AntecSuccTacletGoalTemplate) {
            final Sequent replWith = ((AntecSuccTacletGoalTemplate) gt).replaceWith();

            replaceAtPos(replWith.succedent(), currentSequent, posOfFind, matchCond, goal, ruleApp,
                services, termLabelState,
                new TacletLabelHint(TacletOperation.REPLACE_AT_SUCCEDENT, replWith));
            if (!replWith.antecedent().isEmpty()) {
                // The base addToAntec documents a "null for head" position; adding the replaced
                // formulas at the head of the antecedent is intended here.
                addToAntec(replWith.antecedent(), currentSequent, null, posOfFind, matchCond, goal,
                    ruleApp, services, termLabelState,
                    new TacletLabelHint(TacletOperation.REPLACE_TO_ANTECEDENT, replWith));
            }
        }
    }

    /**
     * {@inheritDoc}
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    @Override
    protected void applyAdd(Sequent add, TermLabelState termLabelState,
            SequentChangeInfo currentSequent,
            @Nullable PosInOccurrence whereToAdd, PosInOccurrence posOfFind,
            MatchResultInfo matchCond, Goal goal, TacletApp ruleApp, Services services) {
        // The base addToAntec/addToSucc document a "null for head" position; whereToAdd (possibly
        // null) and null are the intended positions for the added semisequents.
        addToAntec(add.antecedent(), currentSequent, null, posOfFind, matchCond, goal, ruleApp,
            services, termLabelState,
            new TacletLabelHint(TacletOperation.ADD_ANTECEDENT, add));
        addToSucc(add.succedent(), currentSequent, whereToAdd, posOfFind, matchCond, goal, ruleApp,
            services, termLabelState,
            new TacletLabelHint(TacletOperation.ADD_SUCCEDENT, add));
    }
}
