/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.math.BigInteger;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.metaconstruct.arith.JPolynomial;

import org.key_project.logic.Term;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.StableCost;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Return zero only if the value of one (left) polynomial always will be (less or equal) or (less)
 * than the value of a second (right) polynomial. Both polynomials can optionally be multiplied with
 * some constant before comparison.
 */
@NullMarked
@StableCost
public final class PolynomialValuesCmpFeature extends BinaryTacletAppFeature {

    /** Which polynomial-value relation an instance checks. */
    private enum Cmp {
        LT, LEQ, EQ, DIVIDES
    }

    private final ProjectionToTerm left, right;
    private final @Nullable ProjectionToTerm leftCoeff, rightCoeff;
    private final Cmp cmp;

    private PolynomialValuesCmpFeature(ProjectionToTerm left, ProjectionToTerm right,
            @Nullable ProjectionToTerm leftCoeff, @Nullable ProjectionToTerm rightCoeff,
            Cmp cmp) {
        this.left = left;
        this.right = right;
        this.leftCoeff = leftCoeff;
        this.rightCoeff = rightCoeff;
        this.cmp = cmp;
    }

    public static Feature lt(ProjectionToTerm left, ProjectionToTerm right) {
        return lt(left, right, null, null);
    }

    public static Feature lt(ProjectionToTerm left, ProjectionToTerm right,
            @Nullable ProjectionToTerm leftCoeff, @Nullable ProjectionToTerm rightCoeff) {
        return new PolynomialValuesCmpFeature(left, right, leftCoeff, rightCoeff, Cmp.LT);
    }

    public static Feature leq(ProjectionToTerm left, ProjectionToTerm right) {
        return leq(left, right, null, null);
    }

    public static Feature leq(ProjectionToTerm left, ProjectionToTerm right,
            @Nullable ProjectionToTerm leftCoeff, @Nullable ProjectionToTerm rightCoeff) {
        return new PolynomialValuesCmpFeature(left, right, leftCoeff, rightCoeff, Cmp.LEQ);
    }

    public static Feature eq(ProjectionToTerm left, ProjectionToTerm right) {
        return eq(left, right, null, null);
    }

    public static Feature eq(ProjectionToTerm left, ProjectionToTerm right,
            @Nullable ProjectionToTerm leftCoeff, @Nullable ProjectionToTerm rightCoeff) {
        return new PolynomialValuesCmpFeature(left, right, leftCoeff, rightCoeff, Cmp.EQ);
    }

    public static Feature divides(ProjectionToTerm left, ProjectionToTerm right) {
        return divides(left, right, null, null);
    }

    public static Feature divides(ProjectionToTerm left, ProjectionToTerm right,
            @Nullable ProjectionToTerm leftCoeff, @Nullable ProjectionToTerm rightCoeff) {
        return new PolynomialValuesCmpFeature(left, right, leftCoeff, rightCoeff, Cmp.DIVIDES);
    }

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> p_goal, MutableState mState) {
        final TacletApp tacletApp = (TacletApp) app;
        final Goal goal = (Goal) p_goal;
        return compare(getPolynomial(left, leftCoeff, tacletApp, pos, goal, mState),
            getPolynomial(right, rightCoeff, tacletApp, pos, goal, mState));
    }

    private boolean compare(Polynomial leftPoly, Polynomial rightPoly) {
        return switch (cmp) {
            case LT -> leftPoly.valueLess(rightPoly);
            case LEQ -> leftPoly.valueLeq(rightPoly);
            case EQ -> leftPoly.valueEq(rightPoly);
            case DIVIDES -> dividesCmp(leftPoly, rightPoly);
        };
    }

    private static boolean dividesCmp(Polynomial leftPoly, Polynomial rightPoly) {
        // we currently only support constant polynomials
        assert leftPoly.getParts().isEmpty();
        assert rightPoly.getParts().isEmpty();
        if (leftPoly.getConstantTerm().signum() == 0) {
            return true;
        }
        if (rightPoly.getConstantTerm().signum() == 0) {
            return false;
        }
        return leftPoly.getConstantTerm().mod(rightPoly.getConstantTerm().abs()).signum() == 0;
    }

    private Polynomial getPolynomial(ProjectionToTerm polyProj,
            @Nullable ProjectionToTerm coeffProj,
            TacletApp app, PosInOccurrence pos, Goal goal, MutableState mState) {
        final Services services = goal.proof().getServices();
        final Polynomial poly =
            JPolynomial.create(
                java.util.Objects.requireNonNull(polyProj.toTerm(app, pos, goal, mState),
                    "polynomial projection has no term"),
                services);

        if (coeffProj == null) {
            return poly;
        }
        final Term coeffT = coeffProj.toTerm(app, pos, goal, mState);
        if (coeffT == null) {
            return poly;
        }

        final BigInteger coeff =
            new BigInteger(
                services.getTypeConverter().getIntegerLDT().convertToDecimalString(coeffT));
        return poly.multiply(coeff);
    }
}
