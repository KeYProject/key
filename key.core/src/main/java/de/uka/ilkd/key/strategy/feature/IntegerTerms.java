/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.math.BigInteger;
import java.util.Comparator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.rule.metaconstruct.arith.JMonomial;
import de.uka.ilkd.key.rule.metaconstruct.arith.JPolynomial;

import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/** Operations on integer terms and comparisons of integers. */
@NullMarked
record IntegerTerms(Services services, IntegerLDT integerLDT) {
    IntegerTerms(Services services) {
        this(services, services.getTypeConverter().getIntegerLDT());
    }

    /** Returns true if the term has the sort {@code int}. */
    boolean isInteger(Term term) {
        return term.sort() == integerLDT.targetSort();
    }

    /** Returns true if the term is an integer literal. */
    boolean isLiteral(Term term) {
        return term.op() == integerLDT.getNumberSymbol();
    }

    /**
     * Returns true for addition, subtraction, negation, multiplication and number literals, which
     * {@link #getPolynomial} converts into a polynomial.
     */
    boolean isPolynomialOperator(Operator op) {
        return op == integerLDT.getAdd() || op == integerLDT.getSub()
                || op == integerLDT.getNeg() || op == integerLDT.getMul()
                || op == integerLDT.getNumberSymbol();
    }

    /**
     * Returns true for if-then-else, equality, and the functions of the integer LDT, such as
     * {@code +} and {@code <}.
     */
    boolean isArithmetic(Operator op) {
        return op == IfThenElse.IF_THEN_ELSE || op == Equality.EQUALS
                || op instanceof Function function && integerLDT.containsFunction(function);
    }

    /**
     * Returns true if the term is neither a formula nor an arithmetic term (see
     * {@link #isArithmetic}). Its integer arguments then count as indices, such as {@code i} in
     * {@code arr(i)} and in {@code f(i)}.
     */
    boolean hasIndices(Term term) {
        return term.sort() != JavaDLTheory.FORMULA && !isArithmetic(term.op());
    }

    /** Returns true for an inequality and for an equation between integer terms. */
    boolean isComparison(Term term) {
        return getSign(term.op()) != 0 || term.op() == Equality.EQUALS && isInteger(term.sub(0));
    }

    /** Returns 1 for greater (or equal), -1 for less (or equal), and 0 for other operators. */
    int getSign(Operator op) {
        if (op == integerLDT.getGreaterOrEquals() || op == integerLDT.getGreaterThan()) {
            return 1;
        }
        return op == integerLDT.getLessOrEquals() || op == integerLDT.getLessThan() ? -1 : 0;
    }

    /** Returns the integer term as a polynomial. */
    Polynomial getPolynomial(Term number) {
        final Operator op = number.op();
        if (op == integerLDT.getAdd()) {
            return getPolynomial(number.sub(0)).add(getPolynomial(number.sub(1)));
        } else if (op == integerLDT.getSub()) {
            return getPolynomial(number.sub(0)).sub(getPolynomial(number.sub(1)));
        } else if (op == integerLDT.getNeg()) {
            return getPolynomial(number.sub(0)).multiply(BigInteger.ONE.negate());
        }
        return JPolynomial.create(number, services);
    }

    /**
     * Returns {@code a - b} if both are integer terms whose difference is a constant, such as 2 for
     * {@code i + 2} and {@code i}; otherwise null.
     */
    @Nullable
    BigInteger getConstantDifference(Term a, Term b) {
        if (!isInteger(a) || !isInteger(b)) {
            return null;
        }
        final Polynomial difference = getPolynomial(a).sub(getPolynomial(b));
        return difference.getParts().isEmpty() ? difference.getConstantTerm() : null;
    }

    /** Returns the sign of a - b, or 0 if the difference is not constant. */
    int compare(Term a, Term b) {
        final BigInteger difference = getConstantDifference(a, b);
        return difference == null ? 0 : difference.signum();
    }

    /**
     * Returns an arithmetic term as a polynomial with its monomials in a fixed order, so that
     * {@code 1 + x} and {@code x + 1} give the same term, and {@code jdiv} or {@code jmod} of two
     * literals as a literal. Other terms are returned unchanged.
     */
    JTerm normalize(JTerm term) {
        final Operator op = term.op();
        if ((op == integerLDT.getJDivision() || op == integerLDT.getJModulo())
                && isLiteral(term.sub(0)) && isLiteral(term.sub(1))) {
            final BigInteger dividend = getPolynomial(term.sub(0)).getConstantTerm();
            final BigInteger divisor = getPolynomial(term.sub(1)).getConstantTerm();
            return divisor.signum() == 0 ? term
                    : toTerm(new Polynomial(op == integerLDT.getJDivision()
                            ? dividend.divide(divisor)
                            : dividend.remainder(divisor),
                        ImmutableList.nil()));
        } else if (!isPolynomialOperator(op) || isLiteral(term)) {
            return term;
        }
        final Polynomial number = getPolynomial(term);
        return toTerm(new Polynomial(number.getConstantTerm(),
            number.getParts().stream()
                    .sorted(Comparator
                            .comparingInt(part -> JMonomial.toTerm(part, services).nameHash()))
                    .collect(ImmutableList.collector())));
    }

    private JTerm toTerm(Polynomial number) {
        return (JTerm) JPolynomial.toTerm(number, services);
    }
}
