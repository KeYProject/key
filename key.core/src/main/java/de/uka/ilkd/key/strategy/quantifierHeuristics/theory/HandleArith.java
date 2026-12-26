/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.theory;

import java.math.BigInteger;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.rule.metaconstruct.arith.JPolynomial;
import de.uka.ilkd.key.strategy.quantifierHeuristics.TriggerUtils;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning.LiteralDecision;

import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Monomial;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;
import org.key_project.util.GenerationalCache;

import org.jspecify.annotations.NullMarked;

/**
 * Decides integer comparisons and equalities by the polynomials of their two sides, either alone
 * or from an integer comparison that is assumed to be true. For example, {@code x + 1 > x} is
 * proved alone, and the axiom {@code x <= 3} proves {@code x <= 5}.
 */
@NullMarked
class HandleArith {

    private static final BigInteger MINUS_ONE = BigInteger.ONE.negate();

    private HandleArith() {}

    /**
     * Returns whether a literal without its leading negations is an integer comparison with
     * {@code <}, {@code <=}, {@code >=} or {@code >}.
     */
    private static boolean isComparison(JTerm literal, Services services) {
        final IntegerLDT integerLDT = services.getTypeConverter().getIntegerLDT();
        final Operator op = TriggerUtils.discardNegations(literal).op();
        return op == integerLDT.getGreaterOrEquals() || op == integerLDT.getLessOrEquals()
                || op == integerLDT.getLessThan() || op == integerLDT.getGreaterThan();
    }

    /**
     * Decides an integer comparison or equality without an axiom. The literal is proved or
     * refuted if its polynomial is a constant, see {@link #getPolynomial}. For example,
     * {@code x + 1 > x} is proved, {@code x = x + 1} is refuted, and {@code x >= 0} stays
     * unknown.
     *
     * @param literal the literal to decide
     * @param services access to the integer theory and the caches
     * @return the decision, {@code UNKNOWN} for every other literal
     */
    static LiteralDecision decide(JTerm literal, Services services) {
        if (isComparison(literal, services)) {
            final Polynomial bound = getPolynomial(literal, services);
            if (bound.valueGeq(BigInteger.ZERO)) {
                return LiteralDecision.PROVED;
            }
            if (bound.valueLess(BigInteger.ZERO)) {
                return LiteralDecision.REFUTED;
            }
        } else if (TriggerUtils.discardNegations(literal).op() == Equality.EQUALS) {
            final Polynomial difference = getPolynomial(literal, services);
            if (difference.valueEq(BigInteger.ZERO)) {
                return TriggerUtils.isNegated(literal) ? LiteralDecision.REFUTED
                        : LiteralDecision.PROVED;
            }
            if (difference.valueUneq(BigInteger.ZERO)) {
                return TriggerUtils.isNegated(literal) ? LiteralDecision.PROVED
                        : LiteralDecision.REFUTED;
            }
        }
        return LiteralDecision.UNKNOWN;
    }

    /**
     * Decides an integer comparison from another one that is assumed to be true.
     *
     * Both are written as {@code p >= 0} and {@code a >= 0}, see {@link #getPolynomial}. The
     * axiom proves the literal if {@code p - a} is a constant that is not negative. It refutes
     * the literal if {@code p + a} is a negative constant. For example, the axiom {@code x >= 1}
     * proves {@code x >= 0} and refutes {@code x <= -1}.
     *
     * @param literal the literal to decide
     * @param axiom the literal assumed to be true
     * @param services access to the integer theory and the caches
     * @return the decision, {@code UNKNOWN} if one of the two is no comparison
     */
    static LiteralDecision decide(JTerm literal, JTerm axiom, Services services) {
        if (isComparison(literal, services) && isComparison(axiom, services)) {
            final Polynomial p = getPolynomial(literal, services);
            final Polynomial a = getPolynomial(axiom, services);
            if (a.valueLeq(p)) {
                return LiteralDecision.PROVED;
            }
            if (p.add(a).valueLess(BigInteger.ZERO)) {
                return LiteralDecision.REFUTED;
            }
        }
        return LiteralDecision.UNKNOWN;
    }

    /**
     * Returns a hash code of the monomials of the polynomial of a comparison, see
     * {@link #getPolynomial}. The hash code ignores the constant and the signs of the
     * coefficients. A comparison decides another one only if their monomials are equal up to a
     * common sign. For example, {@code x - y >= 0} and {@code y > x + 3} have the same key.
     *
     * @param literal a literal to decide or an axiom
     * @param services access to the integer theory and the caches
     * @return the hash code, or {@link TheoryReasoning#NO_KEY} if the literal is no comparison
     */
    static long getAxiomKey(JTerm literal, Services services) {
        if (!isComparison(literal, services)) {
            return TheoryReasoning.NO_KEY;
        }
        int key = 0;
        for (final Monomial monomial : getPolynomial(literal, services).getParts()) {
            int variables = 1;
            for (final Term variable : monomial.getParts()) {
                variables += variable.hashCode();
            }
            key += (31 + monomial.getCoefficient().abs().hashCode()) * variables;
        }
        return key;
    }

    /**
     * Returns the polynomial of an integer comparison or equality. The result is cached.
     *
     * A comparison holds exactly if its polynomial is not negative. For example, {@code a >= b}
     * and {@code b <= a} yield {@code a - b}, and {@code a > b} yields {@code a - b - 1}. The
     * negation of a comparison with the polynomial {@code p} yields {@code -p - 1}. An equality
     * {@code a = b} and its negation yield {@code a - b}.
     */
    private static Polynomial getPolynomial(JTerm literal, Services services) {
        final GenerationalCache<JTerm, Polynomial> cache =
            services.getCaches().getLiteralPolynomialCache();
        Polynomial result = cache.get(literal);
        if (result == null) {
            result = computePolynomial(literal, services);
            cache.putIfAbsent(literal, result);
        }
        return result;
    }

    /** Computes the polynomial of {@link #getPolynomial} without the cache. */
    private static Polynomial computePolynomial(JTerm literal, Services services) {
        final IntegerLDT integerLDT = services.getTypeConverter().getIntegerLDT();
        final JTerm atom = TriggerUtils.discardNegations(literal);
        final Operator op = atom.op();
        final Polynomial left = JPolynomial.create(atom.sub(0), services);
        final Polynomial right = JPolynomial.create(atom.sub(1), services);
        if (op == Equality.EQUALS) {
            return left.sub(right);
        }
        Polynomial bound =
            op == integerLDT.getGreaterOrEquals() || op == integerLDT.getGreaterThan()
                    ? left.sub(right)
                    : right.sub(left);
        if (op == integerLDT.getGreaterThan() || op == integerLDT.getLessThan()) {
            bound = bound.add(MINUS_ONE);
        }
        return TriggerUtils.isNegated(literal) ? bound.multiply(MINUS_ONE).add(MINUS_ONE) : bound;
    }
}
