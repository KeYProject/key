/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.util.*;
import java.util.function.BiFunction;
import java.util.function.Function;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.strategy.feature.NonDuplicateAppFeature;

import org.key_project.logic.Name;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.Rule;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.ComponentStrategy;
import org.key_project.prover.strategy.ComponentStrategy.StrategyAspect;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.feature.AutomatedRuleFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.MatchedAssumesFeature;
import org.key_project.prover.strategy.costbased.feature.RuleSetDispatchFeature;
import org.key_project.prover.strategy.costbased.termProjection.FocusProjection;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

/// Combines a list of component strategies [ComponentStrategy] into a unified strategy. Theory
/// combination
/// is based on the costs computed by each component strategy. Age of the rule
/// application is used to ensure that any applicable rule will eventually be
/// applied.
///
/// Conflicts (i.e., when more than one component strategy provides a cost
/// computation for one rule set) have to be resolved explicitly by declaring
/// a conflict resolution [#resolveConflict(RuleSetDispatchFeature, RuleSet)].
///
/// Do not create directly. Use [ModularJavaDLStrategyFactory] instead.
public class ModularJavaDLStrategy extends JavaAbstractFeatureStrategy {
    public static final Name NAME = new Name("Modular JavaDL Strategy");

    /// List of component strategies. Order is not strictly important.
    private final List<ComponentStrategy<Goal>> strategies = new ArrayList<>();
    private final StrategyProperties strategyProperties;

    private final Feature reduceInstTillMaxF;
    private final JavaArithTermFeatures tf;
    private final Feature totalCost;
    /// the feature evaluated by [#instantiateApp]; built once, see constructor
    private final Feature totalInstCost;

    private final ResponsibleStrategyCache responsibleStrategyCache;

    /// the conflict-resolution cost dispatcher; kept for {@link #costRuleSetDispatchers}
    private final RuleSetDispatchFeature conflictCostDispatcher;

    // the constructor only calls helper methods that fill its own caches; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "initialization.method.invocation.invalid", "method.invocation.invalid" })
    public ModularJavaDLStrategy(Proof proof, List<ComponentStrategy<Goal>> componentStrategies,
            StrategyProperties properties) {
        super(proof);
        strategies.addAll(componentStrategies);
        this.strategyProperties = properties.clone();
        this.tf = new JavaArithTermFeatures(getServices().getTypeConverter().getIntegerLDT());

        responsibleStrategyCache = new ResponsibleStrategyCache(strategies);

        // if more than one strategy is responsible for a _ruleset_ we need to determine how to
        // resolve the
        // competing computations
        conflictCostDispatcher = resolveConflicts();

        final Feature ifMatchedF = ifZero(MatchedAssumesFeature.create(), longConst(+1));
        Feature reduceCostTillMaxF = new ReduceTillMaxFeature(Feature::computeCost,
            (rule) -> responsibleStrategyCache.getResponsibleStrategies(rule, strategies,
                StrategyAspect.Cost));

        reduceInstTillMaxF = new ReduceTillMaxFeature(
            (s, app, pos, goal, mState) -> Objects.requireNonNull(
                s.instantiateApp(app, pos, goal, mState), "no instantiation cost for " + s.name()),
            (rule) -> responsibleStrategyCache.getResponsibleStrategies(rule, strategies,
                StrategyAspect.Instantiation));

        // the feature for the cost computation. Age (goal time) is NOT part of the strategy cost:
        // it is a first-class container-level term added once by RuleAppContainer.withAge, so the
        // cost here is age-free (this lets cost reuse carry the age-free base forward verbatim).
        totalCost =
            add(AutomatedRuleFeature.getInstance(), ifMatchedF, NonDuplicateAppFeature.INSTANCE,
                reduceCostTillMaxF, conflictCostDispatcher);

        // The feature for instantiateApp, built once instead of on every call.
        // Note that no conflict dispatcher takes part in this sum: resolveConflicts()
        // *moves* the conflicting bindings out of the component dispatchers (see
        // RuleSetDispatchFeature#remove), so any dispatcher built after the one above
        // would be empty and contribute constant zero anyway.
        enableInstantiate();
        totalInstCost =
            add(AutomatedRuleFeature.getInstance(), ifMatchedF, NonDuplicateAppFeature.INSTANCE,
                reduceInstTillMaxF);
        disableInstantiate();
    }

    /**
     * The {@link RuleSetDispatchFeature}s that contribute to a rule's COST (the conflict-resolution
     * dispatcher plus each component strategy's cost dispatcher). Exposed for {@link CostReuse}'s
     * feature-locality classification, which must NOT reach this via reflection from the strategy
     * object (that would traverse the live proof graph the strategy references).
     */
    public List<RuleSetDispatchFeature> costRuleSetDispatchers() {
        final List<RuleSetDispatchFeature> result = new ArrayList<>();
        result.add(conflictCostDispatcher);
        for (ComponentStrategy<Goal> s : strategies) {
            final RuleSetDispatchFeature d = s.getDispatcher(StrategyAspect.Cost);
            if (d != null) {
                result.add(d);
            }
        }
        return result;
    }

    private record StratAndDispatcher(ComponentStrategy<Goal> strategy,
            RuleSetDispatchFeature dispatcher) {
    }

    /**
     * checks for conflicts and resolves known ones (in case an unknown conflict is encountered the
     * method fails with a runtime exception
     *
     * @return the feature implementing the conflict resolution
     */
    private RuleSetDispatchFeature resolveConflicts() {
        var dis = new RuleSetDispatchFeature();
        var dispatchers =
            strategies.stream()
                    .map(s -> new StratAndDispatcher(s,
                        Objects.requireNonNull(s.getDispatcher(StrategyAspect.Cost),
                            "no cost dispatcher for " + s.name())))
                    .toList();
        var map = new HashMap<RuleSet, List<Name>>();
        for (var d : dispatchers) {
            var s = d.strategy;
            for (var rs : d.dispatcher.ruleSets()) {
                var lst = map.computeIfAbsent(rs, r -> new ArrayList<>());
                lst.add(s.name());
            }
        }
        for (var e : map.entrySet()) {
            if (e.getValue().size() > 1) {
                resolveConflict(dis, e.getKey());
            }
        }
        return dis;
    }

    /**
     * resolves known conflicts
     *
     * @param d the RuleSetDispatchFeature to which the conflict resolution will be bound
     * @param rs the RuleSet for which a conflict resolution is required
     * @throws IllegalArgumentException if the conflict cannot be resolved
     */
    private void resolveConflict(RuleSetDispatchFeature d, RuleSet rs) {
        var folStrat = responsibleStrategyCache.getStrategyByName(JFOLStrategy.NAME);
        var intStrat = responsibleStrategyCache.getStrategyByName(JavaIntegerStrategy.NAME);
        var folCost = Objects.requireNonNull(folStrat.getDispatcher(StrategyAspect.Cost),
            "no cost dispatcher for the FOL strategy");
        var intCost = Objects.requireNonNull(intStrat.getDispatcher(StrategyAspect.Cost),
            "no cost dispatcher for the integer strategy");
        final ProjectionToTerm focus = FocusProjection.create(0);
        switch (rs.name().toString()) {
            case "order_terms" -> {
                bindRuleSet(d, "order_terms",
                    ifZero(applyTF("commEqLeft", tf.intF),
                        Objects.requireNonNull(intCost.remove(rs),
                            "no integer cost for " + rs),
                        Objects.requireNonNull(folCost.remove(rs),
                            "no FOL cost for " + rs)));
            }
            case "apply_equations" -> {
                bindRuleSet(d, "apply_equations",
                    ifZero(applyTF(focus, tf.intF),
                        java.util.Objects.requireNonNull(java.util.Objects.requireNonNull(
                            intStrat.getDispatcher(StrategyAspect.Cost)).remove(rs)),
                        java.util.Objects.requireNonNull(java.util.Objects.requireNonNull(
                            folStrat.getDispatcher(StrategyAspect.Cost)).remove(rs))));
            }
            case "apply_equations_andOr" -> {
                if (quantifierInstantiatedEnabled()) {
                    bindRuleSet(d, "apply_equations_andOr",
                        ifZero(applyTF(focus, tf.intF),
                            java.util.Objects.requireNonNull(java.util.Objects.requireNonNull(
                                intStrat.getDispatcher(StrategyAspect.Cost)).remove(rs)),
                            java.util.Objects.requireNonNull(java.util.Objects.requireNonNull(
                                folStrat.getDispatcher(StrategyAspect.Cost)).remove(rs))));
                } else {
                    bindRuleSet(d, "apply_equations_andOr", inftyConst());
                }
            }
            default -> throw new IllegalArgumentException("No resolution defined for " + rs);
        }
    }

    @Override
    public RuleAppCost instantiateApp(RuleApp app, PosInOccurrence pio, Goal goal,
            MutableState mState) {
        return totalInstCost.computeCost(app, pio, goal, mState);
    }

    @Override
    public boolean isStopAtFirstNonCloseableGoal() {
        return Objects.requireNonNull(
            strategyProperties.getProperty(StrategyProperties.STOPMODE_OPTIONS_KEY),
            "no stop mode strategy property").equals(StrategyProperties.STOPMODE_NONCLOSE);
    }

    @Override
    public boolean isApprovedApp(RuleApp app, PosInOccurrence pio, Goal goal) {
        boolean isApproved =
            NonDuplicateAppFeature.INSTANCE.computeCost(app, pio, goal,
                new MutableState()) != TopRuleAppCost.INSTANCE;
        if (!isApproved) {
            return false;
        }
        return reduceTillMax(isApproved, false, Boolean::logicalAnd,
            s -> s.isApprovedApp(app, pio, goal),
            responsibleStrategyCache.getResponsibleStrategies(app.rule(),
                strategies, StrategyAspect.Approval));
    }

    @Override
    public Name name() {
        return NAME;
    }

    /// A reducer method that accumulates something computed by strategies, e.g., cost or approval
    /// (boolean)
    /// and stops once the maximum is reached (top cost or `false`).
    /// @param <R> the result type to be accumulated
    /// @param init initial value
    /// @param max the maximal value; once reached, nothing further is computed
    /// @param accumulator accumulator function
    /// @param mapper maps a strategy to the required value (cost/approval); e.g.,
    /// [ComponentStrategy#computeCost(RuleApp, PosInOccurrence, ProofGoal)]
    /// @param strats the relevant [ComponentStrategy]s for this computation
    private <R> R reduceTillMax(R init, R max, BiFunction<R, R, R> accumulator,
            Function<ComponentStrategy<Goal>, R> mapper,
            LinkedHashSet<ComponentStrategy<Goal>> strats) {
        for (ComponentStrategy<Goal> strategy : strats) {
            init = accumulator.apply(init, mapper.apply(strategy));
            if (init == max) {
                break;
            }
        }
        return init;
    }

    @Override
    public RuleAppCost computeCost(RuleApp app,
            PosInOccurrence pos, ProofGoal<?> goal, MutableState mState) {
        return totalCost.computeCost(app, pos, goal, mState);
    }

    @FunctionalInterface
    private interface StrategyCostFunction {
        RuleAppCost compute(ComponentStrategy<Goal> strategy, RuleApp app,
                PosInOccurrence pos, Goal goal, MutableState mState);
    }

    /// A [Feature] that computes a [RuleAppCost] as defined in
    /// [ModularJavaDLStrategy#reduceInstTillMaxF].
    private class ReduceTillMaxFeature implements Feature {
        /// A function to get the relevant [RuleAppCost] (i.e.,
        /// [Feature#computeCost(RuleApp,PosInOccurrence, ProofGoal, MutableState)] or
        /// [ComponentStrategy#instantiateApp(RuleApp, PosInOccurrence, ProofGoal, MutableState)]).
        private final StrategyCostFunction mapper;
        /// A function to get the relevant strategies for a [Rule]
        private final Function<Rule, LinkedHashSet<ComponentStrategy<Goal>>> ruleToStrategy;

        ReduceTillMaxFeature(StrategyCostFunction mapper,
                Function<Rule, LinkedHashSet<ComponentStrategy<Goal>>> ruleToStrategy) {
            this.mapper = mapper;
            this.ruleToStrategy = ruleToStrategy;
        }

        @Override
        public RuleAppCost computeCost(RuleApp app,
                PosInOccurrence pos, ProofGoal<?> goal, MutableState mState) {
            return reduceTillMax(NumberRuleAppCost.getZeroCost(), TopRuleAppCost.INSTANCE,
                RuleAppCost::add, s -> mapper.compute(s, app, pos, (Goal) goal, mState),
                ruleToStrategy.apply(app.rule()));
        }
    }

    private boolean quantifierInstantiatedEnabled() {
        return !StrategyProperties.QUANTIFIERS_NONE
                .equals(strategyProperties.getProperty(StrategyProperties.QUANTIFIERS_OPTIONS_KEY));
    }
}
