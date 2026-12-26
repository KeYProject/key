/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import de.uka.ilkd.key.macros.FilterStrategy;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.Taclet;

import org.key_project.logic.Name;
import org.key_project.prover.indexing.RuleAppIndexMode;
import org.key_project.prover.rules.Rule;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.Strategy;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.Nullable;

import static org.key_project.prover.indexing.RuleAppIndexMode.INTERACTIVE;

/// A strategy wrapper that adds or restricts rule applications based on configuration.
/// Used by the `auto` command to customize which rules are available during automatic proof search.
/// Supports priority assignments (high, medium, low, or numeric) and rule set filtering.
///
/// @author Mattias Ulbrich
class AdditionalRulesStrategy extends FilterStrategy {
    /** Name of that strategy */
    private static final Name NAME = new Name(
        AdditionalRulesStrategy.class.getSimpleName());

    private static final Map<String, String> TRANSLATIONS =
        Map.of("high", "-50", "medium", "1000", "low", "10000");
    private static final RuleAppCost DEFAULT_PRIORITY = NumberRuleAppCost.create(1000);

    private final List<Pair<String, RuleAppCost>> additionalRules;
    private final boolean exclusive;

    // the constructor only calls helper methods that fill its own caches; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "initialization.method.invocation.invalid" })
    public AdditionalRulesStrategy(Strategy<Goal> delegate, String additionalRules,
            boolean exclusive) {
        super(delegate);
        this.additionalRules = parseAddRules(additionalRules);
        this.exclusive = exclusive;
    }

    private List<Pair<String, RuleAppCost>> parseAddRules(String additionalRules) {
        List<Pair<String, RuleAppCost>> result = new ArrayList<>();
        for (String entry : additionalRules.trim().split(" *, *")) {
            String[] parts = entry.split(" *= *", 2);
            RuleAppCost prio;
            if (parts.length == 2) {
                String prioStr = parts[1];
                if (prioStr.equals("off")) {
                    prio = TopRuleAppCost.INSTANCE;
                }
                prioStr = TRANSLATIONS.getOrDefault(prioStr, prioStr);
                try {
                    prio = NumberRuleAppCost.create(Integer.parseInt(prioStr));
                } catch (NumberFormatException e) {
                    throw new IllegalArgumentException(
                        "Invalid value for additional rule: " + parts[1]);
                }
            } else {
                prio = DEFAULT_PRIORITY;
            }

            result.add(new Pair<>(parts[0], prio));
        }
        return result;
    }

    @Override
    public Name name() {
        return NAME;
    }

    @Override
    public RuleAppIndexMode getRuleAppIndexMode() {
        return INTERACTIVE;
    }

    @Override
    public RuleAppCost computeCost(RuleApp app, PosInOccurrence pio, Goal goal) {
        RuleAppCost localCost = computeLocalCost(app.rule());
        if (localCost != null) {
            return localCost;
        }
        return super.computeCost(app, pio, goal);
    }

    @Override
    public boolean isApprovedApp(RuleApp app, PosInOccurrence pio, Goal goal) {
        RuleAppCost localCost = computeLocalCost(app.rule());
        if (localCost != null) {
            return true;
        }
        if (exclusive) {
            return false;
        } else {
            return super.isApprovedApp(app, pio, goal);
        }
    }

    private @Nullable RuleAppCost computeLocalCost(Rule rule) {
        String name = rule.name().toString();
        Optional<RuleAppCost> cost = lookup(name);
        if (cost.isPresent()) {
            return cost.get();
        }

        if (rule instanceof Taclet taclet) {
            for (RuleSet rs : taclet.getRuleSets()) {
                String rname = rs.name().toString();
                cost = lookup(rname);
                if (cost.isPresent()) {
                    return cost.get();
                }
            }
        }

        return null;
    }

    private Optional<RuleAppCost> lookup(String name) {
        return additionalRules.stream()
                .filter(nameAndPrio -> name.matches(nameAndPrio.first))
                .findFirst()
                .map(p -> p.second);
    }

    @Override
    public boolean isStopAtFirstNonCloseableGoal() {
        return false;
    }


}
