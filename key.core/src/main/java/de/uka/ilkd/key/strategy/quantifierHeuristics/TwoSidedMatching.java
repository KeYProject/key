/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Objects;
import java.util.Set;
import java.util.function.Function;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.Constraint;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.EqualityConstraint;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.Metavariable;

import org.key_project.logic.Term;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.util.collection.DefaultImmutableMap;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableMap;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Matching triggers within another quantifier expression. The unification through
 * EqualityConstraint binds a metavariable to ground non-rigid terms as well: the metavariable
 * stands for a quantifier instance, and soundness rests on the wary substitution applied when
 * the taclet is applied, not on the matching. A known limitation: it is unclear whether certain
 * instantiations are lost due to too strict type checks in EqualityConstraint.
 */
@NullMarked
class TwoSidedMatching {

    private final UniTrigger trigger;
    private final @Nullable Term triggerWithMVs;
    private final Substitution targetSubstWithMVs;
    private final Substitution triggerSubstWithMVs;
    private final @Nullable Term targetWithMVs;
    /** The if-then-else metavariables of the trigger, computed on the first match. */
    private @Nullable Set<IfThenElseMetavariable> ifThenElseMetavariables;

    /**
     * creates an instance of a two sided matching
     *
     * @param trigger the UniTrigger
     * @param targetTerm the term to match
     * @param services the Services
     */
    TwoSidedMatching(UniTrigger trigger, Term targetTerm, Services services) {
        this.trigger = trigger;
        this.targetSubstWithMVs = ReplacerOfQuanVariablesWithMetavariables
                .createSubstitutionForVars(targetTerm, true, services);
        this.triggerSubstWithMVs = trigger.getTriggerSetThisBelongsTo().getReplacementWithMVs();

        if (targetSubstWithMVs.isGround()) {
            this.targetWithMVs =
                targetSubstWithMVs.apply(TriggerUtils.discardQuantifiers(targetTerm), services);
        } else {
            this.targetWithMVs = null;
        }
        if (triggerSubstWithMVs.isGround()) {
            this.triggerWithMVs = triggerSubstWithMVs.apply(trigger.getTriggerTerm(), services);
        } else {
            this.triggerWithMVs = null;
        }
    }

    /**
     * returns the found matchings
     *
     * @param services the Services
     * @return the found matchings
     */
    ImmutableSet<Substitution> getSubstitutions(Services services) {
        if (triggerWithMVs == null || targetWithMVs == null) {
            // non ground subs not supported yet
            return DefaultImmutableSet.nil();
        }
        return getAllSubstitutions(targetWithMVs, services);
    }

    private ImmutableSet<Substitution> getAllSubstitutions(Term target, Services services) {
        ImmutableSet<Substitution> allsubs =
            match(Objects.requireNonNull(triggerWithMVs), target, services);
        final var op = target.op();
        if (!(op instanceof JModality || op instanceof UpdateApplication)) {
            for (int i = 0; i < target.arity(); i++) {
                allsubs = allsubs.union(getAllSubstitutions(target.sub(i), services));
            }
        }
        return allsubs;
    }

    /**
     * Matches the trigger with a term by unification and returns the substitutions for the
     * variables of the trigger.
     *
     * Unification binds the metavariable of a variable to a term. This term can contain further
     * metavariables. For example, unifying the trigger {@code p(x, c)} with {@code p(g(Y), Y)}
     * binds the metavariable of {@code x} to {@code g(Y)} and {@code Y} to {@code c}. The first
     * substitution contains only the bound terms without metavariables, so {@code x} has no
     * instance in it. Another element of a multi-trigger can bind {@code x}. The second
     * substitution contains the bound terms with their metavariables replaced by their
     * instantiations, so the instance of {@code x} is {@code g(c)}. It is returned only if it
     * differs from the first one.
     */
    // Constraint is deprecated wholesale (quantifierHeuristics.constraint); no replacement API
    // exists.
    @SuppressWarnings("deprecation")
    private ImmutableSet<Substitution> match(Term triggerTerm, Term targetTerm, Services services) {
        ImmutableSet<Substitution> result = DefaultImmutableSet.nil();
        final Constraint c =
            Constraint.BOTTOM.unify((JTerm) targetTerm, (JTerm) triggerTerm, services);
        if (!(c instanceof EqualityConstraint unifier)) {
            return result;
        }
        final ImmutableMap<QuantifiableVariable, Term> bound =
            collectGroundInstances(mv -> getBoundTerm(unifier, mv), services);
        if (isMatch(bound, unifier, services)) {
            result = result.add(new Substitution(bound));
        }
        if (bound.size() < trigger.getUniVariables().size()) {
            final ImmutableMap<QuantifiableVariable, Term> instantiated =
                collectGroundInstances(mv -> unifier.getInstantiation(mv, services), services);
            if (isMatch(instantiated, unifier, services) && !instantiated.equals(bound)) {
                result =
                    result.add(Substitution.createWithInstantiatedMetavariables(instantiated));
            }
        }
        return result;
    }

    /**
     * Returns the term a metavariable is bound to, directly or through other metavariables. For
     * example, if {@code X} is bound to {@code Y} and {@code Y} to {@code g(Z)}, the result for
     * {@code X} is {@code g(Z)}. The result is null if the last metavariable is not bound.
     */
    // deprecated without a replacement, see match
    @SuppressWarnings("deprecation")
    private static @Nullable JTerm getBoundTerm(EqualityConstraint unifier, Metavariable mv) {
        JTerm term = unifier.getDirectInstantiation(mv);
        while (term != null && term.op() instanceof Metavariable next) {
            term = unifier.getDirectInstantiation(next);
        }
        return term;
    }

    /**
     * Collects the ground instances of the variables of the trigger, see {@link #isGround}. The
     * instance of a variable is the term that {@code instantiation} returns for its metavariable.
     * The result is empty if this term is null or a metavariable for some variable.
     */
    private ImmutableMap<QuantifiableVariable, Term> collectGroundInstances(
            Function<Metavariable, @Nullable JTerm> instantiation, Services services) {
        ImmutableMap<QuantifiableVariable, Term> instances = DefaultImmutableMap.nilMap();
        for (final QuantifiableVariable variable : trigger.getUniVariables()) {
            final Term mv = triggerSubstWithMVs.getSubstitutedTerm(variable);
            final Term instance =
                instantiation.apply((Metavariable) Objects.requireNonNull(mv).op());
            if (instance == null || instance.op() instanceof Metavariable) {
                return DefaultImmutableMap.nilMap();
            }
            if (isGround(instance, services)) {
                instances = instances.put(variable, instance);
            }
        }
        return instances;
    }

    /**
     * Returns whether the instances are a match. They are a match if they are not empty and
     * contain all variables of the trigger. An element of a multi-trigger may leave variables
     * without an instance. Each if-then-else metavariable must stand for an expansion of its
     * term.
     */
    @SuppressWarnings("deprecation")
    private boolean isMatch(ImmutableMap<QuantifiableVariable, Term> instances,
            EqualityConstraint unifier, Services services) {
        if (instances.isEmpty() || !trigger.isElementOfMultitrigger()
                && instances.size() != trigger.getUniVariables().size()) {
            return false;
        }
        if (ifThenElseMetavariables == null) {
            ifThenElseMetavariables = IfThenElseMetavariable.collectFrom(
                Objects.requireNonNull(triggerWithMVs, "trigger with metavariables"), services);
        }
        if (ifThenElseMetavariables.isEmpty()) {
            return true;
        }
        final Substitution match = new Substitution(instances);
        for (final var mv : ifThenElseMetavariables) {
            if (!mv.matches(unifier.getInstantiation(mv, services), match,
                expansion -> !containsTrigger(expansion), services)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Whether a branch contains a trigger with all variables of this trigger. {@link TriggersSet}
     * does not select the term around such a trigger.
     */
    private boolean containsTrigger(Term branch) {
        return !(branch.op() instanceof QuantifiableVariable)
                && trigger.getUniVariables().subset(branch.freeVars());
    }

    /**
     * Returns whether a term contains neither a metavariable nor a constant that stands for an
     * existentially quantified variable.
     */
    private boolean isGround(Term t, Services services) {
        return EqualityConstraint.metaVars(t, services).isEmpty()
                && !triggerSubstWithMVs.termContainsValue(t)
                && !targetSubstWithMVs.termContainsValue(t);
    }
}
