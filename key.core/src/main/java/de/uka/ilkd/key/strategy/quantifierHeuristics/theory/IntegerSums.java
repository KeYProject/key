/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.theory;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.metaconstruct.arith.JPolynomial;

import org.key_project.logic.op.Operator;

/** The terms that the integer theory solves for a variable. */
public final class IntegerSums {

    private IntegerSums() {}

    /**
     * Whether the term's top operator is one the polynomial decomposition takes apart. Besides the
     * sum and product this covers difference and negation, which the proof search rewrites into
     * them.
     *
     * @param term a term
     * @param services access to the integer operators
     * @return whether the top operator carries polynomial structure
     */
    public static boolean isSum(JTerm term, Services services) {
        final IntegerLDT integerLDT = services.getTypeConverter().getIntegerLDT();
        final Operator op = term.op();
        return op == integerLDT.getAdd() || op == integerLDT.getSub() || op == integerLDT.getMul()
                || op == integerLDT.getNeg();
    }

    /**
     * Returns the normal form of an integer term. Equal sums have the same normal form.
     *
     * @param term the term to normalize
     * @param services access to the integer operators and to term construction
     * @return the normal form
     */
    public static JTerm normalize(JTerm term, Services services) {
        return (JTerm) JPolynomial.toTerm(JPolynomial.create(term, services), services);
    }
}
