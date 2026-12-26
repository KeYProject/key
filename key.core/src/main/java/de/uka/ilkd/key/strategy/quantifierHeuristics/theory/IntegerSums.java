/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.theory;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.rule.metaconstruct.arith.JMonomial;
import de.uka.ilkd.key.rule.metaconstruct.arith.JPolynomial;

import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;

import org.jspecify.annotations.NullMarked;

/**
 * Sums and products of integers: which terms are built by them, and a normal form for sums.
 */
@NullMarked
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
     * Returns the normal form of an integer term. Sums of the same summands have the same normal
     * form, whatever their order is. A difference and a negation count as one summand; the proof
     * search replaces them by sums. The factors of a product are not ordered.
     *
     * @param term the term to normalize
     * @param services access to the integer operators and to term construction
     * @return the normal form
     */
    public static JTerm normalize(JTerm term, Services services) {
        return toTerm(JPolynomial.create(term, services), services);
    }

    /**
     * Returns the normal form of the difference of two integer terms.
     *
     * @param left an integer term
     * @param right the integer term to subtract
     * @param services access to the integer operators and to term construction
     * @return the normal form
     */
    public static JTerm normalizeDifference(JTerm left, JTerm right, Services services) {
        return toTerm(
            JPolynomial.create(left, services).sub(JPolynomial.create(right, services)), services);
    }

    private static JTerm toTerm(Polynomial sum, Services services) {
        final List<Term> summands = new ArrayList<>();
        sum.getParts().forEach(summand -> summands.add(JMonomial.toTerm(summand, services)));
        summands.sort(IntegerSums::compare);
        final TermBuilder tb = services.getTermBuilder();
        JTerm result = tb.zTerm(sum.getConstantTerm().toString());
        for (final Term summand : summands) {
            result = tb.add(result, (JTerm) summand);
        }
        return result;
    }

    /**
     * Compares two terms by the names of their symbols. Terms with different symbols of the same
     * names are not ordered.
     *
     * @param first a term
     * @param second another term
     * @return a negative number, zero or a positive number as for a comparator
     */
    public static int compare(Term first, Term second) {
        if (first == second) {
            return 0;
        }
        int result = first.op().name().compareTo(second.op().name());
        if (result == 0) {
            result = Integer.compare(first.arity(), second.arity());
        }
        for (int i = 0; result == 0 && i < first.arity(); i++) {
            result = compare(first.sub(i), second.sub(i));
        }
        return result;
    }
}
