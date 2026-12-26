/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.IntegerSums;

import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;

/**
 * The expansions of a literal in which {@link TriggersSet} searches for triggers.
 *
 * In an expansion, each if-then-else term of the literal is replaced by its then-branch or by its
 * else-branch, or it stays as it is. The trigger {@code p(x)} of
 * {@code p(\if (x > 0) \then (x) \else (0))} occurs only in an expansion. It matches {@code p(a)},
 * and no trigger of the literal as it stands does.
 *
 * The number of all expansions is exponential in the number of if-then-else terms. A match only
 * has to bind the variables. So an if-then-else term is replaced by a branch only if a variable
 * is taken from this branch. An {@link IfThenElseMetavariable} replaces each other if-then-else
 * term and matches each of its branches. For
 * {@code q(\if (c1) \then (x) \else (0), \if (c2) \then (1) \else (2))} the expansion
 * {@code q(x, M)} is built, where the metavariable {@code M} matches {@code 1} and {@code 2}. If a
 * variable occurs several times, one expansion is built for each occurrence.
 *
 * In a sum with a variable, the other if-then-else terms are replaced by their branches, too. The
 * integer theory solves such a sum for the variable, for example
 * {@code x + \if (x > 0) \then (1) \else (0)}, and needs the values of its if-then-else terms. An
 * if-then-else term without variables stays as it is and becomes a part of the solution.
 */
@NullMarked
final class IfThenElseExpansion {

    /** What replaces an if-then-else term in an expansion. */
    private enum Replacement {
        /** The then-branch. */
        THEN_BRANCH(1),
        /** The else-branch. */
        ELSE_BRANCH(2),
        /** Nothing. The term stays as it is. */
        NOTHING(0);

        /**
         * The position of the subterm that a variable is taken from: the branch, or the condition
         * if the term stays as it is.
         */
        private final int subterm;

        Replacement(int subterm) {
            this.subterm = subterm;
        }
    }

    private final JTerm literal;
    private final ImmutableSet<QuantifiableVariable> variables;
    private final Map<JTerm, JTerm> metavariables;
    private final Services services;
    private final Set<JTerm> expansions = new LinkedHashSet<>();
    /**
     * The expansions with a metavariable in a sum that have already been handled, with their sums
     * in normal form. Another expansion with equal sums is skipped.
     */
    private final Set<JTerm> expandedSums = new HashSet<>();

    private IfThenElseExpansion(JTerm literal, ImmutableSet<QuantifiableVariable> variables,
            Map<JTerm, JTerm> metavariables, Services services) {
        this.literal = literal;
        this.variables = TriggerUtils.intersect(literal.freeVars(), variables);
        this.metavariables = metavariables;
        this.services = services;
        addExpansions(this.variables, Map.of());
        expansions.remove(literal);
        expansions.add(literal);
    }

    /**
     * Returns the expansions of a literal.
     *
     * @param literal the literal to expand
     * @param variables the variables a trigger can bind
     * @param metavariables the metavariables that replace if-then-else terms, by term; new ones
     *        are added
     * @param services access to term construction and to the integer theory
     * @return the expansions, the literal itself last
     */
    static Set<JTerm> computeExpansions(JTerm literal, ImmutableSet<QuantifiableVariable> variables,
            Map<JTerm, JTerm> metavariables, Services services) {
        return new IfThenElseExpansion(literal, variables, metavariables, services).expansions;
    }

    /**
     * Adds the expansions of the literal. For each of the given variables, one of its occurrences
     * is chosen, and the if-then-else terms around it are replaced such that the expansion
     * contains this occurrence. An expansion is added for each combination of these choices. A
     * variable can also be left out.
     *
     * @param remaining the variables for which no occurrence has been chosen yet
     * @param replacements the replacements of if-then-else terms that follow from the choices so
     *        far
     */
    private void addExpansions(ImmutableSet<QuantifiableVariable> remaining,
            Map<JTerm, Replacement> replacements) {
        if (!remaining.isEmpty()) {
            final QuantifiableVariable variable = remaining.iterator().next();
            final Set<Map<JTerm, Replacement>> choices = new LinkedHashSet<>();
            addChoices(variable, literal, replacements, choices);
            choices.add(replacements);
            for (final Map<JTerm, Replacement> choice : choices) {
                addExpansions(remaining.remove(variable), choice);
            }
            return;
        }
        final JTerm expansion = expand(literal, replacements);
        final Set<IfThenElseMetavariable> inSums = collectMetavariablesInSums(expansion);
        if (inSums.isEmpty()) {
            if (isMatchable(expansion)) {
                expansions.add(expansion);
            }
            return;
        }
        final JTerm conditional = inSums.iterator().next().getIfThenElseTerm();
        if (conditional.freeVars().isEmpty()) {
            addExpansions(remaining, extend(replacements, conditional, Replacement.NOTHING));
        } else if (expandedSums.add(normalizeSums(expansion))) {
            addExpansions(remaining, extend(replacements, conditional, Replacement.THEN_BRANCH));
            addExpansions(remaining, extend(replacements, conditional, Replacement.ELSE_BRANCH));
        }
    }

    /**
     * Adds the replacements that are needed for an expansion to contain a variable, once for each
     * occurrence of the variable.
     *
     * @param variable the variable
     * @param term a subterm of the literal
     * @param replacements the replacements for the if-then-else terms around the subterm
     * @param choices receives the replacements for each occurrence
     */
    private static void addChoices(QuantifiableVariable variable, JTerm term,
            Map<JTerm, Replacement> replacements, Set<Map<JTerm, Replacement>> choices) {
        if (!term.freeVars().contains(variable)) {
            return;
        }
        if (term.op() == variable) {
            choices.add(replacements);
        } else if (term.op() != IfThenElse.IF_THEN_ELSE) {
            for (int i = 0; i < term.arity(); i++) {
                addChoices(variable, term.sub(i), replacements, choices);
            }
        } else {
            for (final Replacement replacement : Replacement.values()) {
                addChoices(variable, term.sub(replacement.subterm),
                    extend(replacements, term, replacement), choices);
            }
        }
    }

    /** Adds a replacement. A term that is needed with both branches stays as it is. */
    private static Map<JTerm, Replacement> extend(Map<JTerm, Replacement> replacements, JTerm term,
            Replacement replacement) {
        final Map<JTerm, Replacement> extended = new LinkedHashMap<>(replacements);
        extended.merge(term, replacement, (r1, r2) -> r1 == r2 ? r1 : Replacement.NOTHING);
        return extended;
    }

    /**
     * Returns the expansion of a term.
     *
     * @param term a subterm of the literal
     * @param replacements the replacements of if-then-else terms; a metavariable replaces each
     *        if-then-else term that is not listed
     * @return the expansion
     */
    private JTerm expand(JTerm term, Map<JTerm, Replacement> replacements) {
        if (term.op() == IfThenElse.IF_THEN_ELSE) {
            final Replacement replacement = replacements.get(term);
            if (replacement == Replacement.THEN_BRANCH || replacement == Replacement.ELSE_BRANCH) {
                return expand(term.sub(replacement.subterm), replacements);
            }
            // A metavariable cannot replace a formula or a term with a variable that is bound
            // inside the literal.
            if (replacement == null && term.sort() != JavaDLTheory.FORMULA
                    && term.freeVars().subset(literal.freeVars())) {
                return metavariables.computeIfAbsent(term, conditional -> services.getTermFactory()
                        .createTerm(new IfThenElseMetavariable(metavariables.size(), conditional)));
            }
        }
        return TriggerUtils.mapSubterms(term, t -> expand(t, replacements), services);
    }

    /**
     * Returns the if-then-else metavariables that occur in a sum with a variable. A sum is left
     * out if it contains an if-then-else term with a variable, because it cannot be solved.
     */
    private Set<IfThenElseMetavariable> collectMetavariablesInSums(JTerm term) {
        if (isSumWithVariable(term)) {
            return containsIfThenElseWithVariable(term) ? Set.of()
                    : IfThenElseMetavariable.collectFrom(term, services);
        }
        final Set<IfThenElseMetavariable> result = new LinkedHashSet<>();
        for (int i = 0; i < term.arity(); i++) {
            result.addAll(collectMetavariablesInSums(term.sub(i)));
        }
        return result;
    }

    /** Whether a term is built by integer operators from a variable and other terms. */
    private boolean isSumWithVariable(JTerm term) {
        if (!IntegerSums.isSum(term, services)) {
            return false;
        }
        for (int i = 0; i < term.arity(); i++) {
            if (term.sub(i).op() instanceof QuantifiableVariable
                    || isSumWithVariable(term.sub(i))) {
                return true;
            }
        }
        return false;
    }

    private static boolean containsIfThenElseWithVariable(JTerm term) {
        if (term.op() == IfThenElse.IF_THEN_ELSE && !term.freeVars().isEmpty()) {
            return true;
        }
        for (int i = 0; i < term.arity(); i++) {
            if (containsIfThenElseWithVariable(term.sub(i))) {
                return true;
            }
        }
        return false;
    }

    /** Replaces each sum with a variable by its normal form, which is the same for equal sums. */
    private JTerm normalizeSums(JTerm term) {
        if (isSumWithVariable(term)) {
            return IntegerSums.normalize(term, services);
        }
        return TriggerUtils.mapSubterms(term, this::normalizeSums, services);
    }

    /**
     * Whether an expansion can match a term. A match binds only the variables that occur in the
     * expansion. So each if-then-else term that is replaced by a metavariable must have a branch
     * without other variables.
     */
    private boolean isMatchable(JTerm expansion) {
        ImmutableSet<QuantifiableVariable> unbound = variables;
        for (final QuantifiableVariable variable : expansion.freeVars()) {
            unbound = unbound.remove(variable);
        }
        for (final var metavariable : IfThenElseMetavariable.collectFrom(expansion, services)) {
            if (!hasExpansionWithout(unbound, metavariable.getIfThenElseTerm())) {
                return false;
            }
        }
        return true;
    }

    /** Whether a term has an expansion in which none of the given variables occurs. */
    private static boolean hasExpansionWithout(ImmutableSet<QuantifiableVariable> excluded,
            JTerm term) {
        if (term.op() instanceof QuantifiableVariable variable) {
            return !excluded.contains(variable);
        }
        if (term.op() == IfThenElse.IF_THEN_ELSE) {
            return hasExpansionWithout(excluded, term.sub(1))
                    || hasExpansionWithout(excluded, term.sub(2));
        }
        for (int i = 0; i < term.arity(); i++) {
            if (!hasExpansionWithout(excluded, term.sub(i))) {
                return false;
            }
        }
        return true;
    }
}
