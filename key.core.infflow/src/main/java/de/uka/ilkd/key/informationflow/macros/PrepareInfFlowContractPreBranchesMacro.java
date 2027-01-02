/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.macros;

import de.uka.ilkd.key.informationflow.FocusIsSubFormulaOfInfFlowContractAppFeature;
import de.uka.ilkd.key.logic.label.ParameterlessTermLabel;
import de.uka.ilkd.key.macros.StrategyProofMacro;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.strategy.JavaAbstractFeatureStrategy;

import org.key_project.logic.Name;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.Strategy;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.strategy.JavaStaticFeatureCollection.hasLabel;


/**
 * The macro UseInformationFlowContractMacro applies all applicable information flow contracts.
 *
 * @author christoph
 */
@NullMarked
public class PrepareInfFlowContractPreBranchesMacro extends StrategyProofMacro {

    private static final String INF_FLOW_RULENAME_PREFIX = "Use_information_flow_contract";

    private static final String IMP_LEFT_RULENAME = "impLeft";

    private static final String DOUBLE_IMP_LEFT_RULENAME = "doubleImpLeft";

    private static final String AND_RIGHT_RULENAME = "andRight";

    @Override
    public String getName() {
        return "Prepare information flow pre branches";
    }

    @Override
    public String getCategory() {
        return "Information Flow";
    }

    @Override
    public String getDescription() {
        return "Removes the original post condition from information flow "
            + "contract application pre-branches.";
    }


    @Override
    protected Strategy<@NonNull Goal> createStrategy(Proof proof,
            @Nullable PosInOccurrence posInOcc) {
        return new RemovePostStrategy(proof);
    }


    /**
     * This strategy accepts all rule apps for which the rule name starts with a string in the
     * admitted set and rejects everything else.
     */
    protected static class RemovePostStrategy extends JavaAbstractFeatureStrategy {

        private final Name NAME = new Name("RemovePostStrategy");


        public RemovePostStrategy(Proof proof) {
            super(proof);
        }


        @Override
        public @NonNull Name name() {
            return NAME;
        }


        @Override
        public RuleAppCost computeCost(RuleApp ruleApp,
                PosInOccurrence pio, ProofGoal<?> goal,
                MutableState mState) {
            String name = ruleApp.rule().name().toString();
            if (name.equals("hide_right")) {
                return applyTF("b",
                    hasLabel(ParameterlessTermLabel.POST_CONDITION_LABEL))
                        .computeCost(ruleApp, pio,
                            goal, mState);
            } else if (name.equals(AND_RIGHT_RULENAME)) {
                RuleAppCost andRightCost = FocusIsSubFormulaOfInfFlowContractAppFeature.INSTANCE
                        .computeCost(ruleApp, pio, goal, mState);
                return andRightCost.add(NumberRuleAppCost.create(1));
            } else {
                return TopRuleAppCost.INSTANCE;
            }
        }


        @Override
        public boolean isApprovedApp(RuleApp app, PosInOccurrence pio,
                Goal goal) {
            String name = app.rule().name().toString();
            if (!name.equals("hide_right")) {
                return true;
            }

            // approve if
            // - the parent.parent rule application is an information
            // flow contract rule application,
            // - the parent rule application is an impLeft rule application
            // and
            // - we are in the branch where we have to show the left hand side
            // of the implication
            Node parent = goal.node().parent();
            final Node grandparent = parent == null ? null : parent.parent();
            if (parent != null && grandparent != null) {
                return getAppRuleName(parent).equals(IMP_LEFT_RULENAME)
                        && getAppRuleName(grandparent).startsWith(INF_FLOW_RULENAME_PREFIX)
                        && parent.child(0) == goal.node()
                        || getAppRuleName(parent).equals(DOUBLE_IMP_LEFT_RULENAME)
                                && getAppRuleName(grandparent).startsWith(
                                    INF_FLOW_RULENAME_PREFIX)
                                && parent.child(2) != goal.node();
            }
            return false;
        }


        private String getAppRuleName(Node parent) {
            RuleApp parentRuleApp = parent.getAppliedRuleApp();
            if (parentRuleApp == null) {
                throw new NullPointerException("No applied rule app for the node.");
            }
            String parentRuleName = parentRuleApp.rule().name().toString();
            return parentRuleName;
        }

        @Override
        public boolean isStopAtFirstNonCloseableGoal() {
            return false;
        }
    }
}
