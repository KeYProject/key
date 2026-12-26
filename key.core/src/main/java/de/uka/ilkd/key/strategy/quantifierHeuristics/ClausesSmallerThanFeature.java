/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Objects;

import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.strategy.JavaStaticFeatureCollection;

import org.key_project.logic.Term;
import org.key_project.logic.TermOrdering;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.SmallerThanFeature;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

import org.jspecify.annotations.NullMarked;

/**
 * Ordering used to sort the clauses in a quantified formula. This ordering should only be applied
 * if at least one of the two clauses contains more than one literal (otherwise, use
 * <code>LiteralsSmallerThanFeature</code>).
 */
@NullMarked
public class ClausesSmallerThanFeature extends SmallerThanFeature {

    private final ProjectionToTerm left, right;

    private final QuanEliminationAnalyser quanAnalyser = new QuanEliminationAnalyser();

    private final LiteralsSmallerThanFeature litComparator;

    private ClausesSmallerThanFeature(ProjectionToTerm left, ProjectionToTerm right,
            TermOrdering termOrdering, IntegerLDT numbers) {
        super(termOrdering);
        this.left = left;
        this.right = right;
        this.litComparator =
            (LiteralsSmallerThanFeature) LiteralsSmallerThanFeature.create(left, right,
                JavaStaticFeatureCollection.createTermOrdering(), numbers);
    }

    public static Feature create(ProjectionToTerm left, ProjectionToTerm right,
            TermOrdering termOrdering, IntegerLDT numbers) {
        return new ClausesSmallerThanFeature(left, right, termOrdering, numbers);
    }

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> goal, MutableState mState) {
        final Term leftTerm = left.toTerm(app, pos, goal, mState);
        final Term rightTerm = right.toTerm(app, pos, goal, mState);

        final ClauseCollector m1 = new ClauseCollector();
        m1.collect(Objects.requireNonNull(leftTerm));
        final ClauseCollector m2 = new ClauseCollector();
        m2.collect(Objects.requireNonNull(rightTerm));

        return lessThan(m1.getResult(), m2.getResult(), pos, goal);
    }

    /**
     * this overwrites the method of <code>SmallerThanFeature</code>
     */
    @Override
    protected boolean lessThan(Term t1, Term t2, PosInOccurrence focus, ProofGoal<?> goal) {

        final int t1Def = quanAnalyser.eliminableDefinition(t1, focus);
        final int t2Def = quanAnalyser.eliminableDefinition(t2, focus);

        if (t1Def > t2Def) {
            return true;
        }
        if (t1Def < t2Def) {
            return false;
        }

        if (t1.op() == Junctor.OR) {
            if (t2.op() == Junctor.OR) {
                return super.lessThan(t1, t2, focus, goal);
            } else {
                return false;
            }
        } else {
            if (t2.op() == Junctor.OR) {
                return true;
            } else {
                return litComparator.compareTerms(t1, t2, focus, goal);
            }
        }
    }

    private static class ClauseCollector extends Collector {
        protected void collect(Term te) {
            final var op = te.op();
            if (op == Junctor.AND) {
                collect(te.sub(0));
                collect(te.sub(1));
            } else {
                addTerm(te);
            }
        }
    }

}
