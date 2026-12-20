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

import org.jspecify.annotations.Nullable;

/**
 * A metavariable that replaces an if-then-else term in a trigger.
 *
 * It matches each expansion of the term, see {@link IfThenElseExpansion}: the branches, and the
 * term itself. The matching first binds the metavariable to any term. After the match,
 * {@link #matches} checks whether this term is an expansion.
 */
final class IfThenElseMetavariable extends Metavariable {

    /** The if-then-else term that this metavariable replaces. */
    private final JTerm conditional;

    /**
     * Creates a metavariable for an if-then-else term.
     *
     * Of two metavariables, the unification binds the one with the greater name to the other one.
     * The name of this metavariable is greater than the names of those for variables, so that
     * these are bound to terms.
     */
    IfThenElseMetavariable(int number, JTerm conditional) {
        super(new Name("unifier_if_then_else_" + number), conditional.sort());
        this.conditional = conditional;
    }

    JTerm conditional() {
        return conditional;
    }

    @Override
    public boolean equals(Object o) {
        return super.equals(o) && o instanceof IfThenElseMetavariable other
                && conditional.equals(other.conditional);
    }

    @Override
    public int hashCode() {
        return 31 * super.hashCode() + conditional.hashCode();
    }

    /** Returns the metavariables of this class that occur in a term. */
    static Set<IfThenElseMetavariable> occurringIn(Term term, Services services) {
        final Set<IfThenElseMetavariable> result = new LinkedHashSet<>();
        for (final Metavariable metavariable : EqualityConstraint.metaVars(term, services)) {
            if (metavariable instanceof IfThenElseMetavariable ifThenElse) {
                result.add(ifThenElse);
            }
        }
        return result;
    }

    /**
     * Checks whether the term that a match has bound this metavariable to is an expansion of the
     * if-then-else term.
     *
     * @param instance the term that the match has bound this metavariable to
     * @param match the instantiation of the variables by the match
     * @param accepted decides for an expansion whether it may be used
     * @param services access to the integer theory
     * @return whether there is an accepted expansion that equals the instance after the variables
     *         are instantiated
     */
    boolean matches(Term instance, Substitution match, Predicate<JTerm> accepted,
            Services services) {
        return matches((JTerm) instance, conditional, match, accepted, services);
    }

    private static boolean matches(JTerm instance, JTerm term, Substitution match,
            Predicate<JTerm> accepted, Services services) {
        if (term.op() == IfThenElse.IF_THEN_ELSE
                && (matches(instance, term.sub(1), match, accepted, services)
                        || matches(instance, term.sub(2), match, accepted, services))) {
            return true;
        }
        final JTerm expansion = term.op() == IfThenElse.IF_THEN_ELSE
                ? keptExpansion(instance, term, match, services)
                : expansionFor(instance, term, match, services);
        return expansion != null && accepted.test(expansion);
    }

    /** Returns an expansion that equals the instance, or null if there is none. */
    private static @Nullable JTerm expansionFor(JTerm instance, JTerm term, Substitution match,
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
        final JTerm kept = keptExpansion(instance, term, match, services);
        if (kept != null) {
            return kept;
        }
        if (term.op() == IfThenElse.IF_THEN_ELSE) {
            final JTerm expansion = expansionFor(instance, term.sub(1), match, services);
            return expansion != null ? expansion
                    : expansionFor(instance, term.sub(2), match, services);
        }
        // An instantiated sum is not in normal form, but the sums of a sequent are.
        return IntegerSums.isSum(term, services) && values(term, match, services)
                .contains(IntegerSums.normalize(instance, services)) ? term : null;
    }

    /** Returns an expansion with the operator of the term that equals the instance, or null. */
    private static @Nullable JTerm keptExpansion(JTerm instance, JTerm term, Substitution match,
            Services services) {
        if (instance.op() != term.op() || instance.arity() != term.arity()) {
            return null;
        }
        final JTerm[] subs = new JTerm[term.arity()];
        boolean changed = false;
        for (int i = 0; i < subs.length; i++) {
            subs[i] = expansionFor(instance.sub(i), term.sub(i), match, services);
            if (subs[i] == null) {
                return null;
            }
            changed |= subs[i] != term.sub(i);
        }
        return changed
                ? services.getTermFactory().createTerm(term.op(), subs, term.boundVars(), null)
                : term;
    }

    /** Returns the normal forms of the expansions of a sum with the variables instantiated. */
    private static Set<JTerm> values(JTerm term, Substitution match, Services services) {
        final Set<JTerm> values = new LinkedHashSet<>();
        if (term.op() == IfThenElse.IF_THEN_ELSE) {
            values.addAll(values(term.sub(1), match, services));
            values.addAll(values(term.sub(2), match, services));
        } else if (IntegerSums.isSum(term, services)) {
            for (final JTerm first : values(term.sub(0), match, services)) {
                // a negation has one argument only
                for (final JTerm last : term.arity() == 1 ? Set.of(first)
                        : values(term.sub(1), match, services)) {
                    final JTerm[] arguments = term.arity() == 1 ? new JTerm[] { first }
                            : new JTerm[] { first, last };
                    values.add(IntegerSums.normalize(
                        services.getTermFactory().createTerm(term.op(), arguments), services));
                }
            }
        } else {
            values.add(IntegerSums.normalize((JTerm) match.applyWithoutCasts(term, services),
                services));
        }
        return values;
    }
}
