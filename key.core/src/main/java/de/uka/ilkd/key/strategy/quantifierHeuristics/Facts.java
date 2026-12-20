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

/**
 * The literals that hold in a sequent, prepared to decide formulas.
 *
 * Unlike {@link PredictCostProver}, which this class uses, it computes the sums in all literals
 * before it compares them. So {@code p(a[s])} decides {@code p(a[s + -1 + 1])}.
 */
final class Facts {

    private static final Substitution NO_INSTANCES =
        new Substitution(DefaultImmutableMap.nilMap());

    private final Services services;
    private final Congruence equations;
    /** The literals with computed sums, after the equations have been applied. */
    private final PredictCostProver.PreparedAxioms axioms;
    /** The results of {@link #computeSums}, without and with changed equations. */
    private final Map<JTerm, JTerm> sums = new HashMap<>();
    private final Map<JTerm, JTerm> equationForms = new HashMap<>();
    /** The results of {@link #chooseBranches}. */
    private final Map<JTerm, JTerm> chosen = new HashMap<>();

    /**
     * @param literals the literals that hold
     * @param services access to the theories
     */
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
     * Decides an instance of a literal. The facts also choose the branches of its if-then-else
     * terms.
     *
     * @param literal a literal without quantified variables
     * @return whether the facts prove or refute it
     */
    LiteralDecision decideLiteral(JTerm literal) {
        return decide(chooseBranches(literal));
    }

    /**
     * Replaces each if-then-else term by a branch if the facts decide its condition, or if both
     * branches are equal.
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

    /** Applies the equations of the sequent and computes the sums again that they change. */
    private JTerm applyEquations(JTerm term) {
        return computeSums(equations.normalize(term, services.getTermFactory()), true);
    }

    /**
     * Brings sums into a form that is the same for equal sums.
     *
     * @param term the term
     * @param changeEquations whether equations are also brought into a form that is the same for
     *        equivalent equations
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
                result = equationForm(result.sub(0), result.sub(1));
            }
            known.put(term, result);
        }
        return result;
    }

    /** Returns an equation in a form that is the same for equivalent equations. */
    private JTerm equationForm(JTerm left, JTerm right) {
        final Sort integer = services.getTypeConverter().getIntegerLDT().targetSort();
        final JTerm[] sides = { left, right };
        if (left.sort() == integer && right.sort() == integer) {
            sides[0] = IntegerSums.difference(left, right, services);
            sides[1] = IntegerSums.difference(right, left, services);
        }
        Arrays.sort(sides, IntegerSums::compare);
        return services.getTermFactory().createTerm(Equality.EQUALS, sides);
    }

    /** Whether the facts may be applied below a term: not below binders, updates and modalities. */
    private static boolean isRewritable(JTerm term) {
        return term.arity() > 0 && term.boundVars().isEmpty()
                && !(term.op() instanceof JModality || term.op() instanceof UpdateApplication);
    }
}
