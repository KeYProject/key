/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.util.Objects;

import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.UseDependencyContractRule;
import de.uka.ilkd.key.strategy.feature.FramedByOwnershipFeature;
import de.uka.ilkd.key.strategy.feature.NonDuplicateAppModPositionFeature;
import de.uka.ilkd.key.strategy.feature.ReplacewithConditionKnownFeature;
import de.uka.ilkd.key.strategy.feature.TopLevelFindFeature;

import org.key_project.logic.LogicServices;
import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.op.Function;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.proof.rulefilter.SetRuleFilter;
import org.key_project.prover.rules.IBuiltInRule;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.AbstractFeatureStrategy;
import org.key_project.prover.strategy.ComponentStrategy;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.feature.ConditionalFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.RuleSetDispatchFeature;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/// Strategy for the rules of the universe type system.
///
/// Do not create directly. Use [UniverseStrategyFactory] instead.
public class UniverseStrategy extends AbstractFeatureStrategy<Goal>
        implements ComponentStrategy<Goal> {
    public static final Name NAME = new Name("Universe Strategy");

    private final Proof proof;

    /// The cost offset of dependency contract applications, or `null` if the strategy does not
    /// handle them.
    private final @Nullable Feature dependencyContractF;

    // the constructor calls helpers that configure the strategy fields; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "NullAway", "initialization.method.invocation.invalid",
        "method.invocation.invalid" })
    public UniverseStrategy(Proof proof, StrategyProperties strategyProperties) {
        this.proof = proof;
        setupCostComputationF(costComputationDispatcher);
        setupApprovalF(approvalDispatcher);
        dependencyContractF = setupDependencyContractF(strategyProperties);
    }

    /// Returns the cost offset of dependency contract applications. The offset is added to the
    /// cost the Java strategy binds to the rule. Returns `null` if dependency contracts are
    /// switched off, or if the proof does not have the symbols of the universe type system.
    private @Nullable Feature setupDependencyContractF(StrategyProperties strategyProperties) {
        final Namespace<@NonNull Function> functions = proof.getNamespaces().functions();
        final Function repfp = functions.lookup(new Name("repfp"));
        final Function createdRepfp = functions.lookup(new Name("createdRepfp"));
        final Function undom = functions.lookup(new Name("undom"));
        final Function dominates = functions.lookup(new Name("dominates"));
        if (repfp == null || createdRepfp == null || undom == null || dominates == null
                || !StrategyProperties.DEP_ON.equals(
                    strategyProperties.getProperty(StrategyProperties.DEP_OPTIONS_KEY))) {
            return null;
        }
        final SetRuleFilter dependencyContractFilter = new SetRuleFilter();
        dependencyContractFilter.addRuleToSet(UseDependencyContractRule.INSTANCE);
        return ConditionalFeature.createConditional(dependencyContractFilter,
            ifZero(FramedByOwnershipFeature.create(repfp, createdRepfp, undom, dominates),
                longConst(UniverseCost.FRAMED_DEPENDENCY_CONTRACT_OFFSET)));
    }

    private void setupCostComputationF(RuleSetDispatchFeature d) {
        // These rules also carry the rule sets of their standard counterpart. The cost bound
        // here is added to the cost of the counterpart.
        bindRuleSet(d, "simplify_prog_universe", UniverseCost.PREFER_TO_STANDARD_RULE);

        bindRuleSet(d, "universe_field_ownership",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(UniverseCost.FIELD_OWNERSHIP)));

        bindRuleSet(d, "universe_saturate",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(UniverseCost.SATURATE)));

        bindRuleSet(d, "universe_saturate_lazy",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(UniverseCost.SATURATE_LAZY)));

        // These rules replace a select term by a conditional term over ownership facts. They
        // are applied only if the sequent contains the facts.
        bindRuleSet(d, "universe_dismiss_select",
            add(ReplacewithConditionKnownFeature.INSTANCE,
                longConst(UniverseCost.DISMISS_SELECT)));
        bindRuleSet(d, "universe_simplify_select",
            add(ReplacewithConditionKnownFeature.INSTANCE,
                longConst(UniverseCost.SIMPLIFY_SELECT)));

        // These rules add the equation of two different objects to the succedent. The
        // equation in the succedent itself is no occasion to add it again.
        bindRuleSet(d, "universe_disequality",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                ifZero(TopLevelFindFeature.SUCC_WITH_UPDATE, inftyConst(),
                    longConst(UniverseCost.DISEQUALITY))));
    }

    private void setupApprovalF(RuleSetDispatchFeature d) {
        // The sequent can change between the cost computation and the application of a rule.
        final Feature nonDuplicate = NonDuplicateAppModPositionFeature.INSTANCE;
        bindRuleSet(d, "universe_field_ownership", nonDuplicate);
        bindRuleSet(d, "universe_saturate", nonDuplicate);
        bindRuleSet(d, "universe_saturate_lazy", nonDuplicate);
        bindRuleSet(d, "universe_disequality", nonDuplicate);
        bindRuleSet(d, "universe_dismiss_select", ReplacewithConditionKnownFeature.INSTANCE);
        bindRuleSet(d, "universe_simplify_select", ReplacewithConditionKnownFeature.INSTANCE);
    }

    @Override
    public boolean isStopAtFirstNonCloseableGoal() {
        return false;
    }

    @Override
    public boolean isApprovedApp(RuleApp app, PosInOccurrence pio, Goal goal) {
        return approvalDispatcher.computeCost(app, pio, goal,
            new MutableState()) != TopRuleAppCost.INSTANCE;
    }

    @Override
    public RuleAppCost instantiateApp(RuleApp app, PosInOccurrence pio, Goal goal,
            MutableState mState) {
        return longConst(0).computeCost(app, pio, goal, mState);
    }

    @Override
    public Name name() {
        return NAME;
    }

    @Override
    public RuleAppCost computeCost(RuleApp app,
            PosInOccurrence pos, ProofGoal<?> goal, MutableState mState) {
        final RuleAppCost cost = costComputationDispatcher.computeCost(app, pos, goal, mState);
        if (dependencyContractF == null || cost instanceof TopRuleAppCost) {
            return cost;
        }
        return cost.add(dependencyContractF.computeCost(app, pos, goal, mState));
    }

    @Override
    public boolean isResponsibleFor(IBuiltInRule<Goal> rule) {
        return dependencyContractF != null && rule instanceof UseDependencyContractRule;
    }

    @Override
    protected RuleSet getHeuristic(String p_name) {
        final NamespaceSet nss = proof.getNamespaces();
        final Namespace<@NonNull RuleSet> ns = nss.ruleSets();
        final RuleSet h = ns.lookup(new Name(p_name));

        return Objects.requireNonNull(h, "Did not find the rule set " + p_name);
    }

    @Override
    protected LogicServices getServices() {
        return proof.getServices();
    }
}
