/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.Junctor;

import org.key_project.logic.op.Operator;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.strategy.feature.ClassAxioms.getUnlimitedOperator;

/**
 * Checks whether the recursion of an observer term ends within a bounded number of unfoldings.
 * <p>
 * To unfold a term, the formulas and terms that its class axiom taclets add are rewritten with
 * {@link SequentRewriter}, for example {@code n} by {@code 3} if the antecedent contains
 * {@code n = 3}, and then {@code 3 > 0} by true. Recursive calls are not replaced by values from
 * the sequent. Each recursive call that remains is unfolded in the same way and replaced by its
 * value. The recursion ends if no recursive call remains, except calls with the same arguments as a
 * call whose unfolding is in progress. For example, if the antecedent contains {@code n = 3}, the
 * call {@code sum(n)} with {@code sum(k) = k > 0 ? k + sum(k - 1) : 0} unfolds to {@code sum(2)},
 * {@code sum(1)} and {@code sum(0)}, and the recursion ends.
 * </p>
 *
 * <p>
 * An unfolding is decided if its rewritten formulas and terms contain only literals, true and
 * false, logical and arithmetic operators, and recursive calls, such as {@code 3 + sum(2)}.
 * Otherwise it is undecided, such as {@code a[3] + sum(2)}. The check fails after
 * {@link #MAX_UNFOLDINGS} unfoldings, or after more than {@link #MAX_UNDECIDED} undecided
 * unfoldings that contain a recursive call. A recursion that ends later counts as not ending.
 * </p>
 */
@NullMarked
final class BoundedUnfolding {
    /**
     * the maximal number of undecided unfoldings that contain a recursive call (see the class
     * comment). The query expansion uses the same bound for literal arguments, see
     * {@link QueryExpandCost#CONSIDERED_AS_BIG_LITERAL}.
     */
    private static final int MAX_UNDECIDED = 7;
    /** the maximal number of unfoldings, decided or undecided */
    private static final int MAX_UNFOLDINGS = 100;

    private final JTerm observerTerm;
    private final Operator observer;
    private final ClassAxioms classAxioms;
    private final SequentRewriter rewriter;
    private final IntegerTerms numbers;
    private final TermBuilder tb;
    /**
     * the unfolded terms and their values. A term is its own value while its unfolding is in
     * progress, and also afterwards if all that its class axiom taclets add are formulas.
     */
    private final Map<JTerm, JTerm> values = new HashMap<>();
    /** the number of undecided unfoldings so far that contain a recursive call */
    private int undecided = 0;

    BoundedUnfolding(JTerm observerTerm, ClassAxioms classAxioms, SequentRewriter rewriter,
            Services services) {
        this.observerTerm = rewriter.normalize(observerTerm);
        this.classAxioms = classAxioms;
        this.rewriter = rewriter;
        observer = getUnlimitedOperator(observerTerm, services);
        numbers = new IntegerTerms(services);
        tb = services.getTermBuilder();
    }

    /**
     * Returns true if the recursion ends within the bounds. Decided unfoldings count only towards
     * {@link #MAX_UNFOLDINGS}: their class axioms contain no undecided condition, so they add no
     * case distinction to the proof.
     */
    boolean isTerminating() {
        return unfold(observerTerm) != null;
    }

    /**
     * Unfolds the observer term and returns its value. Returns null if a bound is exceeded, if no
     * class axiom taclet adds anything for the term, or if a recursive call contains a variable
     * that is bound outside it.
     */
    private @Nullable JTerm unfold(JTerm term) {
        final JTerm known = values.get(term);
        if (known != null) {
            return known;
        } else if (values.size() == MAX_UNFOLDINGS) {
            return null;
        }
        // a recursive call with the same arguments is not unfolded again
        values.put(term, term);
        final List<JTerm> axioms = new ArrayList<>();
        boolean isDecided = true;
        for (JTerm axiom : classAxioms.getAddedTerms(term)) {
            if (isDecided || containsRecursiveCall(axiom)) {
                final JTerm rewritten =
                    rewriter.rewrite(rewriter.normalize(axiom), this::isNotRecursive);
                isDecided &= isDecided(rewritten);
                axioms.add(rewritten);
            }
        }
        if (!isDecided && axioms.stream().anyMatch(this::containsRecursiveCall)) {
            undecided++;
        }
        if (axioms.isEmpty() || undecided > MAX_UNDECIDED) {
            return null;
        }
        for (JTerm axiom : axioms) {
            final JTerm value = replaceRecursiveCalls(axiom);
            if (value == null) {
                return null;
            } else if (value.sort() != JavaDLTheory.FORMULA) {
                values.put(term, value);
            }
        }
        return values.get(term);
    }

    /**
     * Unfolds each recursive call in the term and replaces it by its value. Each subterm is
     * rewritten with {@link SequentRewriter}, from the innermost subterms outwards, so that
     * {@code 3 + sum(2)} becomes {@code 6} if {@code sum(2)} has the value {@code 3}. Returns null
     * if a bound is exceeded or if a recursive call contains a variable that is bound outside it.
     */
    private @Nullable JTerm replaceRecursiveCalls(JTerm term) {
        final JTerm[] subs = new JTerm[term.arity()];
        for (int i = 0; i < subs.length; i++) {
            final JTerm sub = replaceRecursiveCalls(term.sub(i));
            if (sub == null) {
                return null;
            }
            subs[i] = sub;
        }
        final JTerm result = rewriter.rewrite(term, subs, this::isNotRecursive);
        return isNotRecursive(result) ? result
                : result.freeVars().isEmpty() ? unfold(result) : null;
    }

    private boolean isNotRecursive(JTerm term) {
        return !classAxioms.isRecursive(term, observer);
    }

    private boolean containsRecursiveCall(JTerm term) {
        return !isNotRecursive(term) || term.subs().exists(this::containsRecursiveCall);
    }

    /**
     * Returns true if the term contains only literals, true and false, logical and arithmetic
     * operators, and recursive calls.
     */
    private boolean isDecided(JTerm term) {
        final Operator op = term.op();
        return numbers.isLiteral(term) || !isNotRecursive(term)
                || (op instanceof Junctor || numbers.isArithmetic(op) || op == tb.TRUE().op()
                        || op == tb.FALSE().op())
                        && !term.subs().exists(sub -> !isDecided(sub));
    }
}
