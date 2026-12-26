/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;


import de.uka.ilkd.key.logic.op.ParametricFunctionInstance;
import de.uka.ilkd.key.strategy.SetTermFeatures;

import org.key_project.logic.Term;
import org.key_project.logic.TermOrdering;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.SmallerThanFeature;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;


@NullMarked
public class SetsSmallerThanFeature extends SmallerThanFeature {

    private final ProjectionToTerm left, right;
    private final SetTermFeatures setFeatures;


    private SetsSmallerThanFeature(ProjectionToTerm left, ProjectionToTerm right,
            SetTermFeatures setFeatures, TermOrdering termOrdering) {
        super(termOrdering);
        this.left = left;
        this.right = right;
        this.setFeatures = setFeatures;
    }


    public static Feature create(ProjectionToTerm left, ProjectionToTerm right,
            SetTermFeatures setFeatures, TermOrdering termOrdering) {
        return new SetsSmallerThanFeature(left, right, setFeatures, termOrdering);
    }


    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> goal, MutableState mState) {
        final Term leftTerm = left.toTerm(app, pos, goal, mState);
        final Term rightTerm = right.toTerm(app, pos, goal, mState);

        return origLessThan(java.util.Objects.requireNonNull(leftTerm),
            java.util.Objects.requireNonNull(rightTerm), pos, goal);
    }


    protected boolean origLessThan(Term leftTerm, Term rightTerm, PosInOccurrence pos,
            ProofGoal<?> goal) {
        // TODO: Why is this method needed?
        final LiteralCollector m1 = new LiteralCollector();
        m1.collect(leftTerm);
        final ImmutableList<Term> literalsLeftTerm = m1.getResult();

        final LiteralCollector m2 = new LiteralCollector();
        m2.collect(rightTerm);
        final ImmutableList<Term> literalsRightTerm = m2.getResult();

        return super.lessThan(literalsLeftTerm, literalsRightTerm, pos, goal);
    }


    private class LiteralCollector extends Collector {

        protected void collect(Term te) {
            if (te.op() instanceof ParametricFunctionInstance pfi
                    && (pfi.getBase() == setFeatures.union
                            || pfi.getBase() == setFeatures.intersect
                            || pfi.getBase() == setFeatures.disjoint)) {
                collect(te.sub(0));
                collect(te.sub(1));
            } else {
                addTerm(te);
            }
        }
    }

}
