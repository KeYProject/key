/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.math.BigInteger;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.SortedSet;
import java.util.TreeSet;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.logic.op.Quantifier;

import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Monomial;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

import static de.uka.ilkd.key.strategy.feature.ClassAxioms.getUnlimitedOperator;
import static de.uka.ilkd.key.strategy.feature.NotBlockedFeature.containsProperly;
import static de.uka.ilkd.key.strategy.feature.NotBlockedFeature.isSameTerm;

/**
 * Computes hash codes of the atomic formulas that are about some arguments of an observer term
 * (defined below). Two terms of the same observer are compared by these hash codes (see
 * {@link NotBlockedFeature}): a formula about the first term and a formula about the second term
 * get the same hash code if they differ only in
 * <ul>
 * <li>the compared arguments, so that {@code o.x > 0} about {@code f(o)} and {@code p.x > 0} about
 * {@code f(p)} get the same hash code,</li>
 * <li>proper subterms of the compared arguments, which all get the same hash code,</li>
 * <li>indices that lie further against the direction of the recursion than the offset (see
 * {@link Arguments}),</li>
 * <li>integer literals, the absolute values of coefficients, the order of summands, the order of
 * the two sides of an equation, and strict and non-strict inequalities, so that {@code o.x > 0},
 * {@code o.x >= 5} and {@code 2 * o.x > 1} get the same hash code,</li>
 * <li>calls of the observer that the recursion does not reach (see {@link #isReachable}), and
 * select terms that read, from a compared argument, a field that the class axioms define
 * recursively, such as {@code o.size} about {@code f(o)} (see {@link ClassAxioms.Symbols}).</li>
 * </ul>
 * <p>
 * The hash codes are computed from the names of operators and sorts, not from identity hash codes.
 * </p>
 *
 * <p>
 * An atomic formula is about the compared arguments if one of them is an argument of a predicate in
 * the formula, such as {@code o} in {@code \invariant_for(o)}, or if an operand in the formula
 * contains one of them and all fields and observers of the operand occur in the class axioms, such
 * as {@code o.next.x} in {@code o.next.x > 0} if the class axioms contain {@code next} and
 * {@code x}. An operand is an argument of a predicate, a side of an equation, or a factor of a
 * summand of an integer term. An integer argument counts only where it occurs as an index, such as
 * {@code i} in {@code a[i]}. So {@code o = null} is not about {@code o}, and {@code i > 0} is not
 * about {@code i}.
 * </p>
 *
 * <p>
 * Each atomic formula of a compound formula gets its own hash code. Unfolding an observer inside a
 * condition or a quantified formula places the formulas of its class axioms deeper than they are in
 * the class axioms.
 * </p>
 */
@NullMarked
final class ArgumentAtoms {
    /**
     * The arguments of an observer term that are compared.
     *
     * @param term the observer term
     * @param positions the positions of the compared arguments
     * @param directions for each argument, the direction of the recursion (see
     *        {@code NotBlockedFeature.Comparison#computeDirection}); where that is 0, the sign of
     *        the constant difference between the argument of the limited term and the one of the
     *        other term, or 0
     * @param offsets for each argument, the offset (see
     *        {@code NotBlockedFeature.Comparison#computeOffset})
     */
    record Arguments(JTerm term, List<Integer> positions, List<Integer> directions,
            List<BigInteger> offsets) {
    }

    /**
     * the hash code of a proper subterm of a compared argument and of an index behind the offset
     */
    private static final long BEFORE = 1;
    /** combined with its position, the hash code of a compared argument */
    private static final long ARGUMENT = 2;
    /** combined with the name of its operator, the hash code of a term */
    private static final long TERM = 3;
    /** the start value of the hash codes of a polynomial and of its summands */
    private static final long SUM = 4;
    /**
     * the hash code of the observer term itself, of a call that the recursion does not reach, and
     * of a recursively defined field of a compared argument; a summand with only this hash code is
     * left out
     */
    private static final long VALUE = 5;

    private final JTerm observerTerm;
    private final Arguments arguments;
    private final ClassAxioms.Symbols symbols;
    private final Services services;
    private final IntegerTerms numbers;
    private final Sort heapSort;
    private final Sort fieldSort;
    private final Sort objectSort;
    private final Operator trueConstant;

    ArgumentAtoms(Arguments arguments, ClassAxioms.Symbols symbols, Services services) {
        this.arguments = arguments;
        this.symbols = symbols;
        this.services = services;
        observerTerm = arguments.term();
        numbers = new IntegerTerms(services);
        final var heapLDT =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT");
        heapSort = heapLDT.targetSort();
        fieldSort = heapLDT.getFieldSort();
        objectSort = services.getJavaInfo().objectSort();
        trueConstant = services.getTermBuilder().TRUE().op();
    }

    /**
     * Returns true if the operator of the formula is not a junctor, a quantifier, an equivalence or
     * a conditional. {@code true} and {@code false} are junctors, so they are not atomic.
     */
    static boolean isAtomic(JTerm formula) {
        final Operator op = formula.op();
        return !(op instanceof Junctor || op instanceof Quantifier) && op != Equality.EQV
                && op != IfThenElse.IF_THEN_ELSE;
    }

    /**
     * Returns the atomic formulas of the formula that are about the arguments, by their hash codes.
     */
    Map<Long, JTerm> collectAtoms(JTerm formula) {
        final Map<Long, JTerm> result = new LinkedHashMap<>();
        collect(formula, result);
        return result;
    }

    private void collect(JTerm formula, Map<Long, JTerm> result) {
        if (isAtomic(formula)) {
            final long hash = new AtomHasher(result).hashAtom(formula);
            if (hash != 0) {
                result.put(hash, formula);
            }
        } else {
            formula.subs().forEach(sub -> collect(sub, result));
        }
    }

    /**
     * Returns the hash code of an atomic formula or of a term, or zero if it is not about the
     * arguments.
     */
    long computeHash(JTerm term) {
        return new AtomHasher(new LinkedHashMap<>()).hashAtom(term);
    }

    /** Returns true if the term has the observer of the observer term, limited or not. */
    private boolean hasSameObserver(JTerm term) {
        return getUnlimitedOperator(term, services) == getUnlimitedOperator(observerTerm, services);
    }

    private boolean isArgument(JTerm term) {
        return arguments.positions().stream().anyMatch(i -> isSameTerm(term, observerTerm.sub(i)));
    }

    /**
     * Returns true if the term selects, from an argument, a field that the class axioms define
     * recursively.
     */
    private boolean isRecursiveField(JTerm term) {
        return term.arity() == 3 && symbols.recursiveFields().contains(term.sub(2).op())
                && isArgument(term.sub(1));
    }

    /**
     * Returns true if all fields and observers of the term occur in the class axioms. Compared
     * arguments, their proper subterms and heap terms are not checked.
     */
    private boolean hasOnlyAxiomSymbols(JTerm term) {
        if (isArgument(term) || arguments.positions().stream()
                .anyMatch(i -> isProperSubterm(term, observerTerm.sub(i)))) {
            return true;
        }
        final Operator op = getUnlimitedOperator(term, services);
        final boolean isFieldOrObserver = op instanceof IObserverFunction
                || term.sort() == fieldSort && op instanceof Function field && field.isUnique();
        return (!isFieldOrObserver || symbols.operators().contains(op)) && !term.subs()
                .exists(sub -> sub.sort() != heapSort && !hasOnlyAxiomSymbols(sub));
    }

    /**
     * Returns true if the recursion of the observer term can reach the other observer term. Each
     * differing object argument of the other term must contain the corresponding argument of the
     * observer term as a proper subterm. In addition, some object argument must differ, or some
     * integer argument must differ and each differing integer argument must lie in the direction of
     * the recursion, by a constant or by containing the argument as a proper subterm.
     */
    private boolean isReachable(JTerm other) {
        boolean isObjectReached = false;
        boolean isIntegerReached = false;
        boolean isIntegerPassed = false;
        for (int i = 0; i < other.arity(); i++) {
            final JTerm argument = observerTerm.sub(i);
            if (argument.sort() != heapSort && !isSameTerm(argument, other.sub(i))) {
                if (numbers.isInteger(argument)) {
                    final int change = numbers.compare(other.sub(i), argument);
                    final boolean isReachable =
                        change == 0 ? isProperSubterm(argument, other.sub(i))
                                : change == arguments.directions().get(i);
                    isIntegerReached |= isReachable;
                    isIntegerPassed |= !isReachable;
                } else if (isProperSubterm(argument, other.sub(i))) {
                    isObjectReached = true;
                } else {
                    return false;
                }
            }
        }
        return isObjectReached || isIntegerReached && !isIntegerPassed;
    }

    /**
     * Returns true if the term is a proper subterm of the other term outside heap terms, is not an
     * integer literal, and has the sort of the other term or, like it, an object sort.
     */
    private boolean isProperSubterm(JTerm term, JTerm other) {
        return !numbers.isLiteral(term) && (term.sort() == other.sort()
                || term.sort().extendsTrans(objectSort) && other.sort().extendsTrans(objectSort))
                && containsProperly(other, term, heapSort);
    }

    private static long mix(long hash, long value) {
        final long result = (hash ^ value) * 0x9E3779B97F4A7C15L;
        return result ^ (result >>> 32);
    }

    /** Computes the hash code of an atomic formula. */
    private final class AtomHasher {
        /** the atomic formulas in the conditions of conditional terms */
        private final Map<Long, JTerm> conditions;

        /**
         * true if the current operand contains a compared object argument, or a compared integer
         * argument as an index
         */
        private boolean containsArgument;
        /** true if the formula is about the arguments */
        private boolean isAboutArguments;

        AtomHasher(Map<Long, JTerm> conditions) {
            this.conditions = conditions;
        }

        long hashAtom(JTerm formula) {
            final JTerm term =
                formula.op() == Equality.EQUALS && formula.sub(1).op() == trueConstant
                        ? formula.sub(0)
                        : formula;
            if (hasSameObserver(term) && hasSameArguments(term)) {
                return VALUE;
            }
            final long result = hashOperand(formula, true);
            return isAboutArguments ? result : 0;
        }

        private boolean hasSameArguments(JTerm term) {
            boolean result = true;
            for (int i = 0; i < term.arity(); i++) {
                result &= isSameTerm(term.sub(i), observerTerm.sub(i));
            }
            return result;
        }

        private long hashTerm(JTerm term) {
            if (term.sort() == heapSort) {
                return mix(TERM, term.nameHash());
            } else if (hasSameObserver(term) && !isReachable(term) || isRecursiveField(term)) {
                return VALUE;
            }
            for (int i : arguments.positions()) {
                final JTerm argument = observerTerm.sub(i);
                if (isSameTerm(term, argument)) {
                    // an integer argument makes a formula about the arguments only as an index
                    containsArgument |= !numbers.isInteger(argument);
                    return mix(ARGUMENT, i);
                } else if (!numbers.isInteger(argument) && isProperSubterm(term, argument)) {
                    return BEFORE;
                }
            }
            if (numbers.isComparison(term)) {
                return hashPolynomial(numbers.getPolynomial(term.sub(0))
                        .sub(numbers.getPolynomial(term.sub(1))),
                    numbers.getSign(term.op()));
            } else if (numbers.isPolynomialOperator(term.op())) {
                return hashPolynomial(numbers.getPolynomial(term), 1);
            }
            return hashSubterms(term);
        }

        /**
         * Computes the hash code of an operand: the atomic formula itself, an argument of a
         * predicate or function, a side of an equation, or a factor of a summand. Sets
         * {@link #isAboutArguments} if the operand is not a formula, contains a compared argument,
         * and is either a compared argument that is an argument of a predicate, or a term whose
         * fields and observers all occur in the class axioms (see
         * {@link ArgumentAtoms#hasOnlyAxiomSymbols}).
         *
         * @param isArgumentOfPredicate true if the operand is an argument of a predicate or
         *        function
         */
        private long hashOperand(JTerm term, boolean isArgumentOfPredicate) {
            final boolean isInTermWithArgument = containsArgument;
            containsArgument = false;
            final long result = hashTerm(term);
            isAboutArguments |= containsArgument && term.sort() != JavaDLTheory.FORMULA
                    && (isArgument(term) ? isArgumentOfPredicate : hasOnlyAxiomSymbols(term));
            containsArgument |= isInTermWithArgument;
            return result;
        }

        /**
         * Computes the hash code of an integer term, or of the difference of both sides of a
         * comparison.
         *
         * @param sign 1 for a sum and for {@code >} and {@code >=}, -1 for {@code <} and
         *        {@code <=}, 0 for an equation; the sign of each summand is the sign of its
         *        coefficient times this sign
         */
        private long hashPolynomial(Polynomial number, int sign) {
            final SortedSet<Long> summands = new TreeSet<>();
            addSummands(number, sign, summands);
            return summands.stream().mapToLong(Long::longValue)
                    .reduce(SUM, ArgumentAtoms::mix);
        }

        private void addSummands(Polynomial number, int sign, SortedSet<Long> result) {
            for (Monomial summand : number.getParts()) {
                final ImmutableList<Term> factors = summand.getParts();
                final int summandSign = sign * summand.getCoefficient().signum();
                if (factors.size() == 1 && factors.head().op() == IfThenElse.IF_THEN_ELSE) {
                    final JTerm term = (JTerm) factors.head();
                    collect(term.sub(0), conditions);
                    addSummands(numbers.getPolynomial(term.sub(1)), summandSign, result);
                    addSummands(numbers.getPolynomial(term.sub(2)), summandSign, result);
                    continue;
                }
                long hash = mix(SUM, summandSign);
                boolean isValue = factors.size() == 1;
                for (Term factor : factors) {
                    final long factorHash = hashOperand((JTerm) factor, false);
                    hash = mix(hash, factorHash);
                    isValue &= factorHash == VALUE;
                }
                if (!isValue) {
                    result.add(hash);
                }
            }
        }

        private long hashSubterms(JTerm term) {
            if (term.op() instanceof QuantifiableVariable variable) {
                return mix(TERM, variable.sort().name().toString().hashCode());
            }
            final long[] subs = new long[term.arity()];
            for (int i = 0; i < subs.length; i++) {
                subs[i] =
                    !numbers.hasIndices(term)
                            ? hashOperand(term.sub(i), term.op() instanceof Function)
                            : numbers.isInteger(term.sub(i)) ? hashIndex(term.sub(i))
                                    : hashTerm(term.sub(i));
            }
            if (term.op() == Equality.EQUALS) {
                Arrays.sort(subs);
            }
            return Arrays.stream(subs).reduce(
                mix(TERM, getUnlimitedOperator(term, services).name().toString().hashCode()),
                ArgumentAtoms::mix);
        }

        /**
         * Computes the hash code of an index (see {@link IntegerTerms#hasIndices}). An index that
         * differs from a compared integer argument by a constant is hashed by the position of the
         * argument and the difference; it gets the hash code of a proper subterm if it lies further
         * against the direction of the recursion than the offset. An index that is a proper subterm
         * of a compared integer argument also gets that hash code.
         */
        private long hashIndex(JTerm number) {
            for (int i : arguments.positions()) {
                final JTerm argument = observerTerm.sub(i);
                final BigInteger distance = numbers.getConstantDifference(number, argument);
                if (distance != null) {
                    if (distance.compareTo(arguments.offsets().get(i))
                            * arguments.directions().get(i) < 0) {
                        return BEFORE;
                    }
                    containsArgument = true;
                    return mix(mix(ARGUMENT, i), distance.longValue());
                } else if (numbers.isInteger(argument)) {
                    if (isProperSubterm(number, argument)) {
                        return BEFORE;
                    } else if (isProperSubterm(argument, number)) {
                        containsArgument = true;
                    }
                }
            }
            return hashTerm(number);
        }
    }
}
