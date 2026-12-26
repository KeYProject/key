/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.LinkedHashSet;
import java.util.Set;
import java.util.function.Predicate;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.EqualityConstraint;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.Metavariable;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.IntegerSums;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.QuantifiableVariable;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A metavariable that replaces an if-then-else term in a trigger.
 *
 * It matches each expansion of the term, see {@link IfThenElseExpansion}: the branches, and the
 * term itself. The matching first binds the metavariable to any term. After the match,
 * {@link #matches} checks whether this term is an expansion.
 */
@NullMarked
final class IfThenElseMetavariable extends Metavariable {

    /** The if-then-else term that this metavariable replaces. */
    private final JTerm ifThenElseTerm;

    /**
     * Creates a metavariable for an if-then-else term.
     *
     * Of two metavariables, the unification binds the one with the greater name to the other one.
     * The name of this metavariable is greater than the names of those for variables, so that
     * these are bound to terms.
     */
    IfThenElseMetavariable(int number, JTerm ifThenElseTerm) {
        super(new Name("unifier_if_then_else_" + number), ifThenElseTerm.sort());
        this.ifThenElseTerm = ifThenElseTerm;
    }

    /** Returns the if-then-else term that this metavariable replaces. */
    JTerm getIfThenElseTerm() {
        return ifThenElseTerm;
    }

    @Override
    public boolean equals(@Nullable Object o) {
        return super.equals(o) && o instanceof IfThenElseMetavariable other
                && ifThenElseTerm.equals(other.ifThenElseTerm);
    }

    @Override
    public int hashCode() {
        return 31 * super.hashCode() + ifThenElseTerm.hashCode();
    }

    /** Returns the metavariables of this class that occur in a term. */
    static Set<IfThenElseMetavariable> collectFrom(Term term, Services services) {
        final Set<IfThenElseMetavariable> result = new LinkedHashSet<>();
        for (final Metavariable metavariable : EqualityConstraint.metaVars(term, services)) {
            if (metavariable instanceof IfThenElseMetavariable ifThenElse) {
                result.add(ifThenElse);
            }
        }
        return result;
    }

    /**
     * Returns whether the term that a match has bound this metavariable to is an expansion of the
     * if-then-else term. For {@code \if (c) \then (x + 1) \else (0)} and the match
     * {@code x := 2}, the terms {@code 3}, {@code 0} and {@code \if (c) \then (3) \else (0)}
     * are expansions.
     *
     * @param instance the term that the match has bound this metavariable to
     * @param match the instantiation of the variables by the match
     * @param accepted the expansions that may be used
     * @param services access to the integer theory
     * @return whether there is an accepted expansion that equals the instance after the variables
     *         are instantiated
     */
    boolean matches(Term instance, Substitution match, Predicate<JTerm> accepted,
            Services services) {
        return matches((JTerm) instance, ifThenElseTerm, match, accepted, services);
    }

    private static boolean matches(JTerm instance, JTerm term, Substitution match,
            Predicate<JTerm> accepted, Services services) {
        if (term.op() == IfThenElse.IF_THEN_ELSE
                && (matches(instance, term.sub(1), match, accepted, services)
                        || matches(instance, term.sub(2), match, accepted, services))) {
            return true;
        }
        final JTerm expansion = term.op() == IfThenElse.IF_THEN_ELSE
                ? findExpansionWithSameOperator(instance, term, match, services)
                : findExpansion(instance, term, match, services);
        return expansion != null && accepted.test(expansion);
    }

    /** Returns the expansion of a term that equals the instance, or null if there is none. */
    private static @Nullable JTerm findExpansion(JTerm instance, JTerm term, Substitution match,
            Services services) {
        if (instance.op() instanceof Metavariable) {
            // A metavariable stands for any term: a variable of a quantified target, or an
            // if-then-else term of the trigger.
            return term;
        }
        if (term.op() instanceof QuantifiableVariable variable) {
            final Term bound = match.getSubstitutedTerm(variable);
            // Without an instantiation the variable is bound inside the if-then-else term.
            return (bound != null ? bound.equals(instance)
                    : instance.op() instanceof QuantifiableVariable) ? term : null;
        }
        final JTerm kept = findExpansionWithSameOperator(instance, term, match, services);
        if (kept != null) {
            return kept;
        }
        if (term.op() == IfThenElse.IF_THEN_ELSE) {
            final JTerm expansion = findExpansion(instance, term.sub(1), match, services);
            return expansion != null ? expansion
                    : findExpansion(instance, term.sub(2), match, services);
        }
        // An instantiated sum is not in normal form, but the sums of a sequent are.
        return IntegerSums.isSum(term, services) && computeValues(term, match, services)
                .contains(IntegerSums.normalize(instance, services)) ? term : null;
    }

    /**
     * Returns an expansion of an if-then-else term that is itself an if-then-else term and equals
     * the instance, or null. Each subterm is replaced by one of its expansions.
     */
    private static @Nullable JTerm findExpansionWithSameOperator(JTerm instance, JTerm term,
            Substitution match,
            Services services) {
        if (instance.op() != term.op() || instance.arity() != term.arity()) {
            return null;
        }
        final JTerm[] subs = new JTerm[term.arity()];
        boolean changed = false;
        for (int i = 0; i < subs.length; i++) {
            final JTerm expanded =
                findExpansion(instance.sub(i), term.sub(i), match, services);
            if (expanded == null) {
                return null;
            }
            subs[i] = expanded;
            changed |= expanded != term.sub(i);
        }
        return changed
                ? services.getTermFactory().createTerm(term.op(), subs, term.boundVars(), null)
                : term;
    }

    /** Returns the normal forms of the expansions of a sum with the variables instantiated. */
    private static Set<JTerm> computeValues(JTerm term, Substitution match, Services services) {
        final Set<JTerm> values = new LinkedHashSet<>();
        if (term.op() == IfThenElse.IF_THEN_ELSE) {
            values.addAll(computeValues(term.sub(1), match, services));
            values.addAll(computeValues(term.sub(2), match, services));
        } else if (IntegerSums.isSum(term, services)) {
            for (final JTerm first : computeValues(term.sub(0), match, services)) {
                if (term.arity() == 1) {
                    // a negation has one argument only
                    final JTerm[] arguments = new JTerm[] { first };
                    values.add(IntegerSums.normalize(
                        services.getTermFactory().createTerm(term.op(), arguments), services));
                } else {
                    for (final JTerm last : computeValues(term.sub(1), match, services)) {
                        final JTerm[] arguments = new JTerm[] { first, last };
                        values.add(IntegerSums.normalize(
                            services.getTermFactory().createTerm(term.op(), arguments),
                            services));
                    }
                }
            }
        } else {
            values.add(IntegerSums.normalize((JTerm) match.applyWithoutCasts(term, services),
                services));
        }
        return values;
    }
}
