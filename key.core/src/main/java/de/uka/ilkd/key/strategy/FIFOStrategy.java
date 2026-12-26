/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.strategy.definition.StrategySettingsDefinition;

import org.key_project.logic.Name;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.RuleAppCost;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * Trivial implementation of the Strategy interface that uses only the goal time to determine the
 * cost of a RuleApp.
 */
public class FIFOStrategy implements JavaStrategy {

    private static final Name NAME = new Name("FIFO");

    private FIFOStrategy() {
    }

    /**
     * Evaluate the cost of a <code>RuleApp</code>.
     *
     * @return the cost of the rule application expressed as a <code>RuleAppCost</code> object.
     *         <code>TopRuleAppCost.INSTANCE</code> indicates that the rule shall not be applied at
     *         all (it is discarded by the strategy).
     */
    @Override
    public RuleAppCost computeCost(RuleApp app,
            PosInOccurrence pio,
            ProofGoal<?> goal,
            MutableState mState) {
        // FIFO ordering is purely the goal age, which RuleAppContainer.withAge adds once per
        // container, so the age-free strategy cost is zero.
        return NumberRuleAppCost.getZeroCost();
    }

    /**
     * Re-Evaluate a <code>RuleApp</code>. This method is called immediately before a rule is really
     * applied
     *
     * @return true iff the rule should be applied, false otherwise
     */
    @Override
    public boolean isApprovedApp(RuleApp app, PosInOccurrence pio,
            Goal goal) {
        return true;
    }

    @Override
    public void instantiateApp(RuleApp app, PosInOccurrence pio, Goal goal,
            org.key_project.prover.strategy.RuleAppCostCollector collector) {}

    @Override
    public @NonNull Name name() {
        return NAME;
    }

    public static final org.key_project.prover.strategy.Strategy<Goal> INSTANCE =
        new FIFOStrategy();

    public static class Factory implements StrategyFactory {
        @Override
        public @NonNull Name name() {
            return NAME;
        }

        @Override
        public org.key_project.prover.strategy.Strategy<Goal> create(Proof proof,
                StrategyProperties properties) {
            return INSTANCE;
        }

        @Override
        public @Nullable StrategySettingsDefinition getSettingsDefinition() {
            return null;
        }
    }

    @Override
    public boolean isStopAtFirstNonCloseableGoal() {
        return false;
    }

}
