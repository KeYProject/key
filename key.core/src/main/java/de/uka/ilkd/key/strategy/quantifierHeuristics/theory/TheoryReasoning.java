/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.theory;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;

import org.key_project.logic.Term;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.util.collection.ImmutableMap;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A theory's own reasoning about terms and literals, as the heuristic needs it: solving an
 * equation for a variable while matching, deciding a literal when a cost is predicted, and
 * permitting a rewrite of the equality reasoning.
 *
 * These questions are about terms alone. A front end whose terms are built from the same theory
 * reuses an implementation unchanged, whatever the programs behind the terms are, which is not so
 * for {@link TriggerSupport}.
 */
@NullMarked
public interface TheoryReasoning {

    /** The outcome of judging a literal for cost prediction. */
    enum LiteralDecision {
        PROVED, REFUTED, UNKNOWN;

        /**
         * @return the decision for the negation of the judged literal
         */
        public LiteralDecision negate() {
            return switch (this) {
                case PROVED -> REFUTED;
                case REFUTED -> PROVED;
                case UNKNOWN -> UNKNOWN;
            };
        }
    }

    /**
     * Solves a trigger subterm against a ground instance when syntactic matching has failed.
     *
     * Basic matching compares the two structures, so a trigger whose array index is written
     * against an offset never matches an instance written absolutely: a read of
     * {@code base + t} does not match one of {@code x}, since {@code x - base} occurs nowhere in
     * the proof. A theory that can invert its own index expressions solves the equation for the
     * variable instead.
     *
     * Instantiating a universally quantified formula with any term is sound, so a solution that
     * turns out not to reproduce the instance costs an instantiation and nothing else.
     *
     * @param pattern a trigger subterm, containing at least one variable not yet bound in
     *        {@code varMap}
     * @param instance the ground term it should match
     * @param varMap the bindings established so far
     * @param services access to the theory's operators
     * @return the extended bindings, or null when this theory cannot solve the equation
     */
    default @Nullable ImmutableMap<QuantifiableVariable, Term> solveForVariable(JTerm pattern,
            JTerm instance,
            ImmutableMap<QuantifiableVariable, Term> varMap, Services services) {
        return null;
    }

    /**
     * Checks whether the literal holds on its own, for cost prediction. The literal is passed
     * already stripped of its leading negations; the caller re-applies them to the returned
     * decision, so an implementation reasons about the positive form only.
     *
     * @param strippedLiteral a literal without leading negations
     * @param services access to the theory operators
     * @return whether this theory proves the literal true, false, or cannot decide it
     */
    default LiteralDecision decideStrippedSelf(JTerm strippedLiteral, Services services) {
        return LiteralDecision.UNKNOWN;
    }

    /**
     * The key of a literal or axiom for which {@link #decideFromAxiom} always returns
     * {@code UNKNOWN}. The cost prediction stores no axiom with this key.
     */
    long NO_KEY = Long.MIN_VALUE;

    /**
     * Returns the key of a literal or an axiom. {@link #decideFromAxiom} returns {@code UNKNOWN} if
     * the keys of the two differ. The cost prediction computes the keys of the axioms once per
     * sequent and calls {@link #decideFromAxiom} only with the axioms that have the key of the
     * literal. By default all keys are equal and every axiom is used.
     *
     * @param literal a literal to decide or an axiom
     * @param services access to the theory operators
     * @return the key, or {@link #NO_KEY}
     */
    default long getAxiomKey(JTerm literal, Services services) {
        return 0;
    }

    /**
     * Checks whether the literal follows from an assumed-true {@code axiom}, for cost prediction.
     * Leading negations of both the literal and the axiom are handled by the implementation.
     *
     * @param literal a literal to decide
     * @param axiom a literal assumed to be true
     * @param services access to the theory operators
     * @return whether the axiom proves the literal true, false, or cannot decide it
     */
    default LiteralDecision decideFromAxiom(JTerm literal, JTerm axiom, Services services) {
        return LiteralDecision.UNKNOWN;
    }

    /**
     * Whether the equality-based normalisation of the cost prediction (see {@code Congruence}) may
     * rewrite occurrences of {@code from} to {@code to}, justified by an assumed equality between
     * the two. The proof search keeps the terms of a theory in a normal form of the theory's own
     * rules, integer terms in polynomial form for example. A theory vetoes here when the rewrite
     * would replace such a normal form, so the decisions of {@link #decideStrippedSelf} and
     * {@link #decideFromAxiom} still see the forms they understand. When a rewrite is vetoed the
     * congruence tries the opposite direction, and leaves the equality out entirely if that is
     * vetoed too.
     *
     * @param from the term whose occurrences would be rewritten
     * @param to the replacement term
     * @param services access to the theory operators
     * @return whether this theory permits the rewrite
     */
    default boolean allowsEqualityRewrite(JTerm from, JTerm to, Services services) {
        return true;
    }
}
