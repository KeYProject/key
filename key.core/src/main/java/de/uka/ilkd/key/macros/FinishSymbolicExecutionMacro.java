/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.macros;

import java.util.Objects;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.strategy.JavaStrategy;

import org.key_project.logic.Name;
import org.key_project.prover.rules.Rule;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.Strategy;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The macro FinishSymbolicExecutionMacro continues automatic rule application until there is no
 * more modality on the sequent.
 * <p>
 * This is done by implementing a delegation {@link JavaStrategy} which assigns to any rule
 * application
 * infinite costs if there is no modality on the sequent.
 *
 * @author mattias ulbrich
 */
@NullMarked
public class FinishSymbolicExecutionMacro extends StrategyProofMacro {

    private static final Name NON_HUMAN_INTERACTION_RULESET = new Name("notHumanReadable");
    private static final Name DELAYED_EXPANSION_RULESET = new Name("delayedExpansion");

    @Override
    public String getName() {
        return "Finish Symbolic Execution";
    }

    @Override
    public String getCategory() {
        return "Auto Pilot";
    }

    @Override
    public String getScriptCommandName() {
        return "symbex";
    }

    @Override
    public String getDescription() {
        return "Continue automatic strategy application until no more modality is on the sequent.";
    }

    /**
     * Checks if a rule is forbidden for symbolic execution macros.
     *
     * @param rule the rule to check
     * @return true if this rule should not be executed by a symbolic execution macro
     */
    public static boolean isForbiddenRule(Rule rule) {
        return isInRuleSet(rule, NON_HUMAN_INTERACTION_RULESET)
                || isInRuleSet(rule, DELAYED_EXPANSION_RULESET);
    }

    private static boolean isInRuleSet(Rule rule, Name ruleSetName) {
        if (rule instanceof Taclet taclet) {
            for (RuleSet rs : taclet.getRuleSets()) {
                if (ruleSetName.equals(rs.name())) {
                    return true;
                }
            }
        }
        return false;
    }

    @Override
    protected Strategy<@NonNull Goal> createStrategy(Proof proof,
            @Nullable PosInOccurrence posInOcc) {
        // The active strategy is configured and set before createStrategy() runs; without it
        // the symbolic execution below would have nothing to steer rule application.
        return new FilterSymbexStrategy(Objects.requireNonNull(proof.getActiveStrategy(),
            "the proof carries an active strategy while the macro runs"));
    }

    /**
     * The Class FilterAppManager is a special strategy assigning to any rule infinite costs if the
     * goal has no modality
     */
    private static class FilterSymbexStrategy extends FilterStrategy {

        private static final Name NAME = new Name(FilterSymbexStrategy.class.getSimpleName());

        /**
         * the modality cache used by this strategy
         */
        private final ModalityCache modalityCache = new ModalityCache();

        public FilterSymbexStrategy(Strategy<@NonNull Goal> delegate) {
            super(delegate);
        }

        @Override
        public Name name() {
            return NAME;
        }

        @Override
        public boolean isApprovedApp(RuleApp app, PosInOccurrence pio, Goal goal) {
            if (!modalityCache.hasModality(goal.node().sequent())) {
                return false;
            }
            if (isForbiddenRule(app.rule())) {
                return false;
            }

            return super.isApprovedApp(app, pio, goal);
        }

        @Override
        public boolean isStopAtFirstNonCloseableGoal() {
            return false;
        }

    }

}
