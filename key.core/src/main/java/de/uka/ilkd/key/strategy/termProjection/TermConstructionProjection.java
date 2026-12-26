/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.termProjection;

import java.util.Objects;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.Goal;

import org.key_project.logic.op.Modality;
import org.key_project.logic.op.Operator;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.StableCost;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

import org.jspecify.annotations.NullMarked;

/**
 * Term projection for constructing a bigger term from a sequence of direct subterms and an
 * operator.
 * <p>
 * NB: this is a rather restricted version of term construction, one can think of also allowing
 * bound variables, etc to be specified
 */
@NullMarked
@StableCost
public class TermConstructionProjection implements ProjectionToTerm {

    private final Operator op;
    private final ProjectionToTerm[] subTerms;


    private TermConstructionProjection(Operator op, ProjectionToTerm[] subTerms) {
        assert !(op instanceof Modality); // XXX
        this.op = op;
        this.subTerms = subTerms;
        assert op.arity() == subTerms.length;
    }

    public static ProjectionToTerm create(Operator op, ProjectionToTerm[] subTerms) {
        return new TermConstructionProjection(op, subTerms);
    }

    @Override
    public JTerm toTerm(RuleApp app, PosInOccurrence pos, ProofGoal<?> p_goal,
            MutableState mState) {
        final Goal goal = (Goal) p_goal;
        final JTerm[] subs = new JTerm[subTerms.length];
        for (int i = 0; i != subTerms.length; ++i) {
            subs[i] = (JTerm) Objects.requireNonNull(subTerms[i].toTerm(app, pos, goal, mState));
        }
        return goal.proof().getServices().getTermFactory().createTerm(op, subs, null, null);
    }

}
