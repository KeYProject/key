/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct.arith;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.AbstractTermTransformer;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.metaconstruct.TransformerMeta;

import org.key_project.logic.Name;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Monomial;

/**
 * Metaoperator for dividing the least common reducible (LCR) of two monomials by the first one: it
 * keeps the variables of the second monomial that are missing in the first and divides its
 * coefficient by the gcd of both coefficients.
 */
@TransformerMeta(name = "#divideLCRMonomials")
public final class DivideLCRMonomials extends AbstractTermTransformer {

    public DivideLCRMonomials() {
        super(new Name("#divideLCRMonomials"), 2);
    }


    /** calculates the resulting term. */
    public JTerm transform(JTerm term, SVInstantiations svInst, Services services) {
        final JTerm arg1 = term.sub(0);
        final JTerm arg2 = term.sub(1);

        final Monomial m1 = JMonomial.create(arg1, services);
        final Monomial m2 = JMonomial.create(arg2, services);

        final Monomial res = m2.divideLCR(m1);
        return (JTerm) JMonomial.toTerm(res, services);
    }

}
