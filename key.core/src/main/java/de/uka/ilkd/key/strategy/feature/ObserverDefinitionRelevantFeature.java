/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

import de.uka.ilkd.key.java.ServiceCaches;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.proof.Goal;

import org.key_project.logic.Name;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.VolatileCost;
import org.key_project.prover.strategy.costbased.termfeature.TermFeature;
import org.key_project.util.GenerationalCache;

import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;

/**
 * Returns zero cost if the find term is a limited observer whose definition is relevant for
 * the sequent. Returns infinite cost otherwise.
 *
 * <p>
 * The definition is relevant if another formula of the sequent contains an instance of a select
 * term of an axiom of the observer (see {@link ObserverDefinition}). It is not relevant if a
 * taclet has limited the unlimited observer on the branch. The limited observer then stems
 * from that taclet application.
 * </p>
 */
// The result depends on the other formulas of the sequent and on the applied rules.
@VolatileCost
public final class ObserverDefinitionRelevantFeature extends BinaryTacletAppFeature {
    public static final Feature INSTANCE = new ObserverDefinitionRelevantFeature();

    private ObserverDefinitionRelevantFeature() {}

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> p_goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";
        final Goal goal = (Goal) p_goal;
        final Services services = goal.proof().getServices();
        final JTerm focus = (JTerm) pos.subTerm();
        final ObserverDefinition definition = definitionOfLimited(focus, goal);
        if (definition == null) {
            return false;
        }
        final List<TermFeature> selectTermFeatures =
            definition.selectTermFeatures(focus, mState);
        if (selectTermFeatures.isEmpty()) {
            return false;
        }
        final ServiceCaches caches = services.getCaches();
        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();
        for (SequentFormula formula : goal.sequent()) {
            if (formula == pos.sequentFormula()) {
                continue;
            }
            for (JTerm selectTerm : selectTerms(formula, caches, heapLDT)) {
                for (TermFeature feature : selectTermFeatures) {
                    if (!(feature.compute(selectTerm, mState,
                        services) instanceof TopRuleAppCost)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    /**
     * Returns the definition of a limited observer. Returns null if the term is not a limited
     * observer or if a taclet has limited the unlimited observer on the branch.
     */
    static @Nullable ObserverDefinition definitionOfLimited(JTerm term, Goal goal) {
        if (!(term.op() instanceof IObserverFunction limited)) {
            return null;
        }
        final Services services = goal.proof().getServices();
        final IObserverFunction unlimited =
            services.getSpecificationRepository().unlimitObs(limited);
        if (unlimited == limited) {
            return null;
        }
        final ObserverDefinition definition = services.getCaches().getObserverDefinitionCache()
                .computeIfAbsent(unlimited,
                    observer -> ObserverDefinition.create(observer, limited, goal));
        return isLimitTacletApplied(definition, unlimited, term, goal) ? null : definition;
    }

    /** Returns the select terms of a formula. They are collected once per formula. */
    private static List<JTerm> selectTerms(SequentFormula formula, ServiceCaches caches,
            HeapLDT heapLDT) {
        final GenerationalCache<SequentFormula, List<JTerm>> cache =
            caches.getSelectTermsCache();
        List<JTerm> result = cache.get(formula);
        if (result == null) {
            final Set<JTerm> selectTerms = new LinkedHashSet<>();
            collectSelectTerms((JTerm) formula.formula(), heapLDT, selectTerms);
            result = List.copyOf(selectTerms);
            cache.putIfAbsent(formula, result);
        }
        return result;
    }

    private static void collectSelectTerms(JTerm term, HeapLDT heapLDT, Set<JTerm> result) {
        if (heapLDT.isSelectOp(term.op())) {
            result.add(term);
        }
        for (JTerm sub : term.subs()) {
            collectSelectTerms(sub, heapLDT, result);
        }
    }

    /**
     * Returns true if a taclet that limits the observer was applied on the branch to the
     * unlimited observer with the subterms of the limited observer.
     */
    private static boolean isLimitTacletApplied(ObserverDefinition definition,
            IObserverFunction unlimited, JTerm limitedTerm, Goal goal) {
        if (definition.limitTaclets().isEmpty()) {
            return false;
        }
        final Services services = goal.proof().getServices();
        final JTerm unlimitedTerm = services.getTermBuilder().func(unlimited,
            limitedTerm.subs().toArray(new JTerm[limitedTerm.arity()]));
        final AppliedRuleAppsNameCache appliedRuleApps =
            services.getCaches().getAppliedRuleAppsNameCache();
        final int fingerprint = AppliedRuleAppsNameCache.focusFingerprint(unlimitedTerm);
        for (Name limitTaclet : definition.limitTaclets()) {
            for (RuleApp applied : appliedRuleApps.get(goal.node(), limitTaclet, fingerprint)) {
                final PosInOccurrence pio = applied.posInOccurrence();
                if (pio != null && RENAMING_TERM_PROPERTY.equalsModThisProperty(
                    unlimitedTerm, pio.subTerm())) {
                    return true;
                }
            }
        }
        return false;
    }
}
