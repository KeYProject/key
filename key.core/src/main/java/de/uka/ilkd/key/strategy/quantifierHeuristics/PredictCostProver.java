/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.ArrayList;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.TermFactory;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning.LiteralDecision;

import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Predicts the cost of instantiating a quantified formula with a candidate term. The instantiated
 * matrix is read as a conjunction of clauses. Each clause is refined against the literals already
 * known true on the sequent, dropping a literal that is false and marking the clause true once one
 * of its literals is proved. The predicted cost combines the sizes of the clauses that remain, so
 * an instantiation that leaves fewer open clauses is cheaper.
 */
@NullMarked
public class PredictCostProver {

    private final TermBuilder tb;

    private final JTerm trueT, falseT;

    /** The literals assumed to be true on the sequent. */
    private final PreparedAxioms axioms;

    /**
     * The literals of the clauses that were refined to a single literal. They are assumed to be
     * true for the remaining clauses. {@link #decide} uses them before the axioms of the sequent,
     * the last added literal first.
     */
    private ImmutableSet<JTerm> addedLiterals = DefaultImmutableSet.nil();

    /** The clauses of the instantiated matrix, a conjunction of disjunctions. */
    private Set<Clause> clauses = new LinkedHashSet<>();

    private final Services services;

    // the constructor only calls helper methods that fill its own caches; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "method.invocation.invalid" })
    private PredictCostProver(JTerm instance, PreparedAxioms axioms, Services services) {
        this.axioms = axioms;
        this.services = services;
        this.tb = services.getTermBuilder();
        this.trueT = tb.tt();
        this.falseT = tb.ff();
        initClauses(instance);
    }

    /**
     * The axioms of one sequent prepared for repeated predictions. The axioms are normalized by
     * the congruence of their equations and stored by their keys, see
     * {@link TheoryReasoning#getAxiomKey}. Outside this package the class is opaque, so the
     * congruence type stays internal. It is built once per sequent and used for every instance.
     */
    public static final class PreparedAxioms {
        /**
         * Equality reasoning over the sequent's assumed equalities. Lets a clause literal already
         * satisfied by an assumed equality be recognised, so the instance is not proposed as a
         * useful step.
         */
        private final Congruence congruence;
        private final ImmutableSet<JTerm> normalized;
        private final List<? extends TheoryReasoning> supports;
        /**
         * For each theory support the axioms by their keys, see
         * {@link TheoryReasoning#getAxiomKey}.
         */
        private final List<Map<Long, List<Axiom>>> axiomsByKey = new ArrayList<>();

        /** An axiom and its position among the axioms of the sequent. */
        private record Axiom(int position, JTerm literal) {
        }

        PreparedAxioms(Congruence congruence, ImmutableSet<JTerm> normalized,
                Services services) {
            this.congruence = congruence;
            this.normalized = normalized;
            supports = services.getProfile().getTheorySupports(false);
            for (final TheoryReasoning support : supports) {
                final Map<Long, List<Axiom>> byKey = new LinkedHashMap<>();
                int position = 0;
                for (final JTerm literal : normalized) {
                    final long key = support.getAxiomKey(literal, services);
                    if (key != TheoryReasoning.NO_KEY) {
                        byKey.computeIfAbsent(key, k -> new ArrayList<>())
                                .add(new Axiom(position, literal));
                    }
                    position++;
                }
                axiomsByKey.add(byKey);
            }
        }

        /**
         * Decides a literal from the axioms with its key. The result is the decision from the
         * first axiom of the sequent from which a theory support proves or refutes the literal.
         *
         * @param literal the normalized literal to decide
         * @param services access to the theory operators
         * @return the decision, {@code UNKNOWN} if no axiom decides the literal
         */
        private LiteralDecision decide(JTerm literal, Services services) {
            LiteralDecision result = LiteralDecision.UNKNOWN;
            int first = Integer.MAX_VALUE;
            for (int s = 0; s < supports.size(); s++) {
                final TheoryReasoning support = supports.get(s);
                final List<Axiom> axioms =
                    axiomsByKey.get(s).getOrDefault(support.getAxiomKey(literal, services),
                        List.of());
                for (final Axiom axiom : axioms) {
                    if (axiom.position >= first) {
                        break;
                    }
                    final LiteralDecision decision =
                        support.decideFromAxiom(literal, axiom.literal, services);
                    if (decision != LiteralDecision.UNKNOWN) {
                        result = decision;
                        first = axiom.position;
                        break;
                    }
                }
            }
            return result;
        }
    }

    /**
     * Prepares the given literals for repeated predictions over one sequent.
     *
     * @param assertList the literals assumed to be true on the sequent
     * @param services access to the theory operators
     * @return the prepared axioms
     */
    public static PreparedAxioms prepare(ImmutableSet<JTerm> assertList, Services services) {
        final Congruence congruence = new Congruence(assertList, services);
        ImmutableSet<JTerm> normalized = assertList;
        if (!congruence.isTrivial()) {
            final TermFactory tf = services.getTermFactory();
            ImmutableSet<JTerm> res = DefaultImmutableSet.nil();
            for (final JTerm lit : assertList) {
                res = res.add(congruence.normalize(lit, tf));
            }
            normalized = res;
        }
        return new PreparedAxioms(congruence, normalized, services);
    }

    /**
     * Predicts the cost of instantiating a quantified formula's matrix with a candidate
     * substitution.
     *
     * @param sub a ground substitution for the quantified variables
     * @param matrix the matrix of the quantified formula
     * @param axioms the prepared axioms of the sequent
     * @param services access to the theory operators
     * @return the predicted cost, or -1 if the substitution is not ground or every clause is
     *         proved true
     */
    public static long computerInstanceCost(Substitution sub, JTerm matrix, PreparedAxioms axioms,
            Services services) {
        if (!sub.isGround()) {
            // non-ground substitutions not supported yet
            return -1;
        }
        return new PredictCostProver((JTerm) sub.applyWithoutCasts(matrix, services), axioms,
            services).cost();
    }

    /**
     * Convenience entry point for callers without a shared congruence: builds one from
     * {@code assertList} and normalises the literals, then predicts the cost. The quantifier
     * instantiation path prepares the axioms once per sequent instead and calls the overload above.
     *
     * @param sub a ground substitution for the quantified variables
     * @param matrix the matrix of the quantified formula
     * @param assertList the literals assumed to be true on the sequent
     * @param services access to the theory operators
     * @return the predicted cost
     */
    public static long computerInstanceCost(Substitution sub, JTerm matrix,
            ImmutableSet<JTerm> assertList, Services services) {
        return computerInstanceCost(sub, matrix, prepare(assertList, services), services);
    }

    /** Splits the instantiated matrix into its clauses. */
    private void initClauses(JTerm instance) {

        for (var t : TriggerUtils.setByOperator(instance, Junctor.AND)) {
            for (ImmutableSet<JTerm> lit : createClause(
                TriggerUtils.setByOperator(t, Junctor.OR))) {
                clauses.add(new Clause(lit));
            }
        }
    }

    /**
     * Gathers the disjuncts of a clause into a literal set.
     *
     * @param set the disjuncts of a clause
     * @return the clause's literals, wrapped in a one-element set
     */
    private ImmutableSet<ImmutableSet<JTerm>> createClause(
            ImmutableSet<org.key_project.logic.Term> set) {
        final ImmutableSet<ImmutableSet<JTerm>> nil = DefaultImmutableSet.nil();
        ImmutableSet<ImmutableSet<JTerm>> res = nil.add(DefaultImmutableSet.<JTerm>nil());
        for (var t : set) {
            ImmutableSet<ImmutableSet<JTerm>> tmp = nil;
            for (ImmutableSet<JTerm> cl : res) {
                tmp = tmp.add(cl.add((JTerm) t));
            }
            res = tmp;
        }
        return res;
    }

    /**
     * Decides a literal without the axioms. The constant {@code true} is proved and
     * {@code false} is refuted. Every other literal is decided by the first theory support that
     * proves or refutes it without its leading negations, for example {@code x + 1 > x}. This
     * decision is negated if the literal has an odd number of leading negations.
     */
    private LiteralDecision decideWithoutAxioms(JTerm literal) {
        final JTerm atom = TriggerUtils.discardNegations(literal);
        if (atom.op() == Junctor.TRUE || atom.op() == Junctor.FALSE) {
            return (atom.op() == Junctor.TRUE) != TriggerUtils.isNegated(literal)
                    ? LiteralDecision.PROVED
                    : LiteralDecision.REFUTED;
        }
        for (final TheoryReasoning support : axioms.supports) {
            final LiteralDecision decision = support.decideStrippedSelf(atom, services);
            if (decision != LiteralDecision.UNKNOWN) {
                return TriggerUtils.isNegated(literal) ? decision.negate() : decision;
            }
        }
        return LiteralDecision.UNKNOWN;
    }

    /**
     * Decides a literal from an axiom. The result is the decision of the first theory support
     * that proves or refutes the literal from the axiom, see
     * {@link TheoryReasoning#decideFromAxiom}.
     */
    private LiteralDecision decideFromAxiom(JTerm literal, JTerm axiom) {
        for (final TheoryReasoning support : axioms.supports) {
            final LiteralDecision decision = support.decideFromAxiom(literal, axiom, services);
            if (decision != LiteralDecision.UNKNOWN) {
                return decision;
            }
        }
        return LiteralDecision.UNKNOWN;
    }

    /**
     * Normalizes a literal with the congruence of the axioms and decides it. The literal is
     * decided without the axioms first, then from the added literals, then from the axioms of the
     * sequent. The first decision other than {@code UNKNOWN} is the result.
     */
    private LiteralDecision decide(JTerm literal) {
        final JTerm normalized = axioms.congruence.normalize(literal, services.getTermFactory());
        LiteralDecision decision = decideWithoutAxioms(normalized);
        final Iterator<JTerm> added = addedLiterals.iterator();
        while (decision == LiteralDecision.UNKNOWN && added.hasNext()) {
            decision = decideFromAxiom(normalized, added.next());
        }
        return decision == LiteralDecision.UNKNOWN ? axioms.decide(normalized, services) : decision;
    }

    /** Returns the predicted cost by refining the clauses against the asserted literals. */
    private long cost() {
        return firstRefine();
    }

    /**
     * Refines every clause against the asserted literals and combines the results into a cost. A
     * clause refined to false makes the whole instance cost 0. Clauses refined to true are dropped.
     * The sizes of the remaining clauses are multiplied. A clause left with a single literal adds
     * that literal to the asserted literals. When every clause is dropped and nothing was added the
     * instance is trivially true and the cost is -1.
     */
    private long firstRefine() {
        long cost = 1;
        boolean assertChanged = false;
        Set<Clause> res = new LinkedHashSet<>();
        for (final Clause c : clauses) {
            c.firstRefine();
            long cCost = c.cost();
            if (cCost == 0) {
                cost = 0;
                res.clear();
                break;
            }
            if (cCost == -1) {
                continue;
            }
            if (c.literals.size() == 1) {
                assertChanged = true;
                final JTerm literal = axioms.congruence.normalize(c.literals.iterator().next(),
                    services.getTermFactory());
                if (!axioms.normalized.contains(literal)) {
                    addedLiterals = addedLiterals.add(literal);
                }
            } else {
                res.add(c);
            }
            cost = cost * cCost;
        }
        clauses = res;
        if (cost == 0) {
            return 0;
        }
        if (res.isEmpty() && !assertChanged) {
            return -1;
        }
        return cost;
    }

    private class Clause implements Iterable<JTerm> {

        /** The literals of this clause. */
        private ImmutableSet<JTerm> literals;

        public Clause(ImmutableSet<JTerm> lits) {
            literals = lits;
        }

        @Override
        public boolean equals(@Nullable Object o) {
            if (!(o instanceof Clause other)) {
                return false;
            }
            return literals.equals(other.literals);
        }

        @Override
        public int hashCode() {
            return literals.hashCode();
        }

        @Override
        public Iterator<JTerm> iterator() {
            return literals.iterator();
        }

        /**
         * @return 0 if this clause refined to false, -1 if it refined to true, otherwise the number
         *         of literals it still has
         */
        public long cost() {
            if (literals.size() == 1 && literals.contains(falseT)) {
                return 0;
            }
            if (literals.contains(trueT)) {
                return -1;
            }
            return literals.size();
        }

        /** Refine this clause by assuming the asserted literals are true. */
        public void firstRefine() {
            literals = this.refine();
        }

        /**
         * Returns the literals of this clause that refining against the asserted literals cannot
         * remove. A single {@code trueT} means the clause is true, a single {@code falseT} means it
         * is false.
         */
        private ImmutableSet<JTerm> refine() {
            ImmutableSet<JTerm> res = DefaultImmutableSet.nil();
            for (final JTerm lit : this) {
                final LiteralDecision decision = decide(lit);
                if (decision == LiteralDecision.PROVED) {
                    return DefaultImmutableSet.<JTerm>nil().add(trueT);
                }
                if (decision == LiteralDecision.UNKNOWN) {
                    res = res.add(lit);
                }
            }
            if (res.size() == 0) {
                res = res.add(falseT);
            }
            return res;
        }

        @Override
        public String toString() {
            return literals.toString();
        }
    }

}
