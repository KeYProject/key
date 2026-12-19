/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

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

/**
 * Matching triggers within another quantifier expression. The unification through
 * EqualityConstraint binds a metavariable to ground non-rigid terms as well: the metavariable
 * stands for a quantifier instance, and soundness rests on the wary substitution applied when
 * the taclet is applied, not on the matching. A known limitation: it is unclear whether certain
 * instantiations are lost due to too strict type checks in EqualityConstraint.
 */
class TwoSidedMatching {

    private final UniTrigger trigger;
    private final Term triggerWithMVs;
    private final Substitution targetSubstWithMVs;
    private final Substitution triggerSubstWithMVs;
    private final Term targetWithMVs;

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
        ImmutableSet<Substitution> allsubs = DefaultImmutableSet.nil();
        Substitution sub = match(triggerWithMVs, target, services);
        if (sub != null
                && (trigger.isElementOfMultitrigger() || sub.isTotalOn(trigger.getUniVariables())
                // sub.containFreevar(trigger.ts.allTerm.
                // varsBoundHere(0).getQuantifiableVariable(0))
                )) {
            allsubs = allsubs.add(sub);
        }
        final var op = target.op();
        if (!(op instanceof JModality || op instanceof UpdateApplication)) {
            for (int i = 0; i < target.arity(); i++) {
                allsubs = allsubs.union(getAllSubstitutions(target.sub(i), services));
            }
        }
        return allsubs;
    }

    /** find a substitution in a allterm by using unification */
    // Constraint is deprecated wholesale (quantifierHeuristics.constraint); no replacement API
    // exists.
    @SuppressWarnings("deprecation")
    private Substitution match(Term triggerTerm, Term targetTerm, Services services) {
        final Constraint c = Constraint.BOTTOM.unify((JTerm) targetTerm,
            (JTerm) triggerTerm, services);
        if (c.isSatisfiable()) {
            ImmutableMap<QuantifiableVariable, Term> sub =
                DefaultImmutableMap.nilMap();
            for (QuantifiableVariable quantifiableVariable : trigger.getUniVariables()) {
                QuantifiableVariable q = quantifiableVariable;
                Term mv = triggerSubstWithMVs.getSubstitutedTerm(q);
                Term t = c.getInstantiation((Metavariable) (mv.op()), services);
                if (t == null || t.op() instanceof Metavariable) {
                    return null;
                }
                if (isGround(t)) {
                    sub = sub.put(q, t);
                }
            }
            if (sub.size() > 0) {
                final Substitution substitution = new Substitution(sub);
                for (final var mv : IfThenElseMetavariable.occurringIn(triggerTerm,
                    services)) {
                    if (!mv.matches(instantiate(c.getInstantiation(mv, services), c, services),
                        substitution, expansion -> !containsTrigger(expansion), services)) {
                        return null;
                    }
                }
                return substitution;
            }
        }
        return null;
    }

    /**
     * Replaces all metavariables in a term by their instantiations. The constraint does not
     * replace the metavariables that occur inside an instantiation.
     */
    @SuppressWarnings("deprecation")
    private static JTerm instantiate(JTerm term, Constraint c, Services services) {
        if (term.op() instanceof Metavariable mv) {
            final JTerm instance = c.getInstantiation(mv, services);
            return instance.op().equals(mv) ? term : instantiate(instance, c, services);
        }
        if (EqualityConstraint.metaVars(term, services).isEmpty()) {
            return term;
        }
        return TriggerUtils.mapSubterms(term, t -> instantiate(t, c, services), services);
    }

    /**
     * Whether a branch contains a trigger with all variables of this trigger. {@link TriggersSet}
     * does not select the term around such a trigger.
     */
    private boolean containsTrigger(Term branch) {
        return !(branch.op() instanceof QuantifiableVariable)
                && trigger.getUniVariables().subset(branch.freeVars());
    }

    private boolean isGround(Term t) {
        return !triggerSubstWithMVs.termContainsValue(t)
                && !targetSubstWithMVs.termContainsValue(t);
    }
}
