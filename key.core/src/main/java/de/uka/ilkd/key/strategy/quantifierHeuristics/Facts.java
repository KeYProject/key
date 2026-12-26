/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.IntegerSums;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning.LiteralDecision;

import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableMap;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;

/**
 * The literals of a sequent that hold: the formulas of the antecedent and the negated formulas of
 * the succedent, without the quantified ones. A formula holds if {@link PredictCostProver} derives
 * it from them, and it is false if the prediction derives its negation.
 *
 * Before the prediction, this class brings the sums in the literals and in the formula into a
 * normal form and applies the equations among the literals. With the literal {@code p(a[s])} the
 * formula {@code p(a[s + -1 + 1])} holds, and with {@code t = 2} the formula {@code q(t + 5)} is
 * {@code q(7)}.
 */
@NullMarked
final class Facts {

    private static final Substitution NO_INSTANCES =
        new Substitution(DefaultImmutableMap.nilMap());

    private final Services services;
    private final Congruence equations;
    /** The literals with sums in normal form, after the equations have been applied. */
    private final PredictCostProver.PreparedAxioms axioms;
    /** The results of {@link #computeSums}, without and with normal forms of equations. */
    private final Map<JTerm, JTerm> sums = new HashMap<>();
    private final Map<JTerm, JTerm> equationForms = new HashMap<>();
    /** The results of {@link #chooseBranches}. */
    private final Map<JTerm, JTerm> chosen = new HashMap<>();

    /**
     * @param literals the literals that hold
     * @param services access to the theories
     */
    // the constructor only calls helper methods that fill its own caches; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "NullAway", "initialization.method.invocation.invalid",
        "method.invocation.invalid" })
    Facts(ImmutableSet<JTerm> literals, Services services) {
        this.services = services;
        ImmutableSet<JTerm> computed = DefaultImmutableSet.nil();
        for (final JTerm literal : literals) {
            computed = computed.add(computeSums(literal, false));
        }
        equations = new Congruence(computed, services);
        ImmutableSet<JTerm> rewritten = DefaultImmutableSet.nil();
        for (final JTerm literal : computed) {
            rewritten = rewritten.add(applyEquations(literal));
        }
        axioms = new PredictCostProver.PreparedAxioms(equations, rewritten, services);
    }

    /**
     * Returns whether a literal holds, is false, or neither. An if-then-else term in it is first
     * replaced by its then-branch if its condition holds and by its else-branch if the condition
     * is false.
     *
     * @param literal a literal without quantified variables
     * @return {@code PROVED} if it holds, {@code REFUTED} if it is false, otherwise {@code UNKNOWN}
     */
    LiteralDecision decideLiteral(JTerm literal) {
        return decide(chooseBranches(literal));
    }

    /**
     * Replaces each if-then-else term by its then-branch if its condition holds, by its
     * else-branch if the condition is false, and by either branch if both are equal.
     */
    private JTerm chooseBranches(JTerm term) {
        if (!isRewritable(term)) {
            return term;
        }
        JTerm result = chosen.get(term);
        if (result == null) {
            result = TriggerUtils.mapSubterms(term, this::chooseBranches, services);
            if (term.op() == IfThenElse.IF_THEN_ELSE) {
                final LiteralDecision condition = decide(result.sub(0));
                result = condition == LiteralDecision.PROVED ? result.sub(1)
                        : condition == LiteralDecision.REFUTED ? result.sub(2)
                                : result.sub(1).equals(result.sub(2)) ? result.sub(1) : result;
            }
            chosen.put(term, result);
        }
        return result;
    }

    private LiteralDecision decide(JTerm formula) {
        final long cost = PredictCostProver.computerInstanceCost(NO_INSTANCES,
            applyEquations(computeSums(formula, false)), axioms, services);
        return cost == -1 ? LiteralDecision.PROVED
                : cost == 0 ? LiteralDecision.REFUTED : LiteralDecision.UNKNOWN;
    }

    /**
     * Replaces the terms that the equations of the literals make equal by one term of their class,
     * then brings the changed sums into normal form again.
     */
    private JTerm applyEquations(JTerm term) {
        return computeSums(equations.normalize(term, services.getTermFactory()), true);
    }

    /**
     * Replaces each sum in a term by its normal form: {@code 1 + x} and {@code x + 1} become the
     * same term.
     *
     * @param term the term
     * @param changeEquations whether integer equations are also replaced by their normal form, see
     *        {@link #normalizeEquation}
     */
    private JTerm computeSums(JTerm term, boolean changeEquations) {
        if (!isRewritable(term)) {
            return term;
        }
        // a subterm can occur many times
        final Map<JTerm, JTerm> known = changeEquations ? equationForms : sums;
        JTerm result = known.get(term);
        if (result == null) {
            result = TriggerUtils.mapSubterms(term, t -> computeSums(t, changeEquations), services);
            if (IntegerSums.isSum(term, services)) {
                result = IntegerSums.normalize(result, services);
            } else if (changeEquations && term.op() == Equality.EQUALS) {
                result = normalizeEquation(result.sub(0), result.sub(1));
            }
            known.put(term, result);
        }
        return result;
    }

    /**
     * Returns the normal form of an equation: {@code a = b + 1}, {@code b + 1 = a} and
     * {@code a - 1 = b} become the same term. The sides of an equation between other terms are
     * ordered.
     */
    private JTerm normalizeEquation(JTerm left, JTerm right) {
        final Sort integer = services.getTypeConverter().getIntegerLDT().targetSort();
        final JTerm[] sides = { left, right };
        if (left.sort() == integer && right.sort() == integer) {
            sides[0] = IntegerSums.normalizeDifference(left, right, services);
            sides[1] = IntegerSums.normalizeDifference(right, left, services);
        }
        Arrays.sort(sides, IntegerSums::compare);
        return services.getTermFactory().createTerm(Equality.EQUALS, sides);
    }

    /**
     * Whether the subterms of a term may be replaced: not below binders, updates and modalities.
     */
    private static boolean isRewritable(JTerm term) {
        return term.arity() > 0 && term.boundVars().isEmpty()
                && !(term.op() instanceof JModality || term.op() instanceof UpdateApplication);
    }
}
