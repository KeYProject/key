/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.termProjection;

import java.math.BigInteger;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.rule.metaconstruct.arith.JMonomial;

import org.key_project.logic.Term;
import org.key_project.prover.strategy.costbased.feature.StableCost;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Monomial;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

import org.jspecify.annotations.NonNull;

@StableCost
public class MonomialColumnOp extends AbstractDividePolynomialsProjection {

    private MonomialColumnOp(ProjectionToTerm leftCoefficient,
            ProjectionToTerm polynomial) {
        super(leftCoefficient, polynomial);
    }

    public static ProjectionToTerm create(ProjectionToTerm leftCoefficient,
            ProjectionToTerm polynomial) {
        return new MonomialColumnOp(leftCoefficient, polynomial);
    }

    @Override
    protected @NonNull Term divide(@NonNull Monomial numerator, @NonNull BigInteger denominator,
            @NonNull Services services) {
        final BigInteger newRightCoeff =
            Monomial.divide(numerator.getCoefficient(), denominator);
        return JMonomial.toTerm(numerator.setCoefficient(newRightCoeff), services);
    }
}
