/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.macros;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.strategy.JavaStrategy;

import org.key_project.prover.indexing.RuleAppIndexMode;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.RuleAppCostCollector;
import org.key_project.prover.strategy.Strategy;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;

@NullMarked
public abstract class FilterStrategy implements JavaStrategy {

    private final Strategy<@NonNull Goal> delegate;

    protected FilterStrategy(Strategy<@NonNull Goal> delegate) {
        this.delegate = delegate;
    }

    @Override
    public boolean isApprovedApp(RuleApp app, PosInOccurrence pio,
            Goal goal) {
        return delegate.isApprovedApp(app, pio, goal);
    }

    @Override
    public RuleAppCost computeCost(RuleApp app,
            PosInOccurrence pio,
            ProofGoal<?> goal, MutableState mState) {
        if (assumesMatched(app) && !isApprovedApp(app, pio, (de.uka.ilkd.key.proof.Goal) goal)) {
            return TopRuleAppCost.INSTANCE;
        }
        return delegate.computeCost(app, pio, goal, mState);
    }

    /**
     * Checks that the assumes clause of a taclet is empty or instantiated
     *
     * @param app the rule application being costed
     * @return whether a taclet application has its assumes clause matched
     */
    private static boolean assumesMatched(RuleApp app) {
        return !(app instanceof TacletApp tacletApp) || tacletApp.assumesInstantionsComplete();
    }

    @Override
    public void instantiateApp(RuleApp app, PosInOccurrence pio, Goal goal,
            RuleAppCostCollector collector) {
        delegate.instantiateApp(app, pio, goal, collector);
    }

    @Override
    public RuleAppIndexMode getRuleAppIndexMode() {
        return delegate.getRuleAppIndexMode();
    }

}
