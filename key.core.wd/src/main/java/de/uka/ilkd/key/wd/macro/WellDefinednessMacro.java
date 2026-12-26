/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.wd.macro;

import de.uka.ilkd.key.macros.StrategyProofMacro;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.ContractPO;
import de.uka.ilkd.key.proof.init.FunctionalOperationContractPO;
import de.uka.ilkd.key.strategy.JavaStrategy;
import de.uka.ilkd.key.wd.*;
import de.uka.ilkd.key.wd.po.*;

import org.key_project.logic.Name;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.RuleAppCostCollector;
import org.key_project.prover.strategy.Strategy;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This macro resolves the well-definedness transformer, i.e. it applies exactly all applicable
 * rules to resolve the operators WD and wd (which are formula/term transformers). These rules all
 * have the prefix defined in {@link #WD_PREFIX}. The macro is only applicable for proof obligations
 * created in {@link WellDefinednessPO} and the Well-Definedness branches in
 * {@link de.uka.ilkd.key.rule.WhileInvariantRule} and
 * {@link de.uka.ilkd.key.rule.AbstractBlockContractRule}.
 *
 * @author Michael Kirsten
 */
@NullMarked
public class WellDefinednessMacro extends StrategyProofMacro {

    public static final String WD_PREFIX = "wd_";
    public static final String WD_BRANCH = "Well-Definedness";

    @Override
    public String getName() {
        return "Well-Definedness Rules";
    }

    @Override
    public @Nullable String getCategory() {
        return null;
    }

    @Override
    public String getDescription() {
        return "Apply only rules to resolve the Well-Definedness transformer.";
    }

    @Override
    protected Strategy<@NonNull Goal> createStrategy(Proof proof,
            @Nullable PosInOccurrence posInOcc) {
        return new WellDefinednessStrategy();
    }

    @Override
    public boolean canApplyTo(Proof proof, ImmutableList<Goal> goals,
            @Nullable PosInOccurrence posInOcc) {
        if (proof == null || proof.isDisposed()
                || !WellDefinednessCheck.isOn(proof.getServices())) {
            return false;
        }
        final ContractPO po = proof.getServices().getSpecificationRepository().getPOForProof(proof);
        if (po instanceof WellDefinednessPO) { // applicable for all well-definedness checks
            return true;
        }
        if (!(po instanceof FunctionalOperationContractPO)) {
            return false;
        }
        for (Goal goal : goals) {
            Node n = goal.node();
            while (n != null) {
                // Applicable in a well-definedness branch (e.g. of a loop statement or a block
                // contract)
                final String branchLabel = n.getNodeInfo().getBranchLabel();
                if (branchLabel != null && branchLabel.equals(WD_BRANCH)) {
                    return true;
                }
                n = n.parent();
            }
        }
        return false;
    }

    /**
     * This strategy accepts all rule apps for which the rule name is a Well-Definedness rule and
     * rejects everything else.
     */
    private static class WellDefinednessStrategy implements JavaStrategy {

        private static final Name NAME = new Name(WellDefinednessStrategy.class.getSimpleName());

        public WellDefinednessStrategy() {
        }

        @Override
        public Name name() {
            return NAME;
        }

        @Override
        public RuleAppCost computeCost(RuleApp ruleApp,
                PosInOccurrence pio, ProofGoal<?> goal,
                MutableState mState) {
            String name = ruleApp.rule().name().toString();
            if (name.startsWith(WD_PREFIX)) {
                return NumberRuleAppCost.getZeroCost();
            } else {
                return TopRuleAppCost.INSTANCE;
            }
        }

        @Override
        public boolean isApprovedApp(RuleApp app, PosInOccurrence pio,
                Goal goal) {
            return true;
        }

        @Override
        public void instantiateApp(RuleApp app, PosInOccurrence pio, Goal goal,
                RuleAppCostCollector collector) {
        }

        @Override
        public boolean isStopAtFirstNonCloseableGoal() {
            return false;
        }
    }
}
