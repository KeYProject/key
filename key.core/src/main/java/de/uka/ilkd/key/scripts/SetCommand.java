/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;


import java.util.ArrayList;
import java.util.HashMap;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.scripts.meta.Documentation;
import de.uka.ilkd.key.scripts.meta.Option;
import de.uka.ilkd.key.scripts.meta.OptionalVarargs;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.JavaStrategy;
import de.uka.ilkd.key.strategy.StrategyFactory;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.strategy.Strategy;
import org.key_project.util.lookup.Property;

import org.jspecify.annotations.Nullable;

/// Configures proof settings and strategy properties.
/// Controls aspects like one-step simplification, maximum proof steps, and custom key-value
/// settings.
/// Supports push/pop of settings stacks for temporary configuration changes.
///
/// @author Mattias Ulbrich
@Documentation(category = "Control",
    value = """
            The `set` command configures various proof settings and strategy properties.

            It can be used to:
            - Enable or disable the one-step simplifier (OSS)
            - Set the maximum number of automatic proof steps
            - Configure strategy-specific settings via key-value pairs
            - Manage a stack of settings configurations (push/pop)
            - Store user-defined data

            Settings changes persist for the remainder of the script execution unless popped from the stack.
            """)
public class SetCommand extends AbstractCommand {
    public static final Property<ArrayList<StrategyProperties>> USER_DATA_SETTINGS_STACK =
        new Property<>("settingsStack");

    public SetCommand() {
        super(Parameters.class);
    }

    @Override
    public void execute(ScriptCommandAst arguments) throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), arguments);

        if (args.settings.isEmpty()) {
            throw new IllegalArgumentException(
                "You have to set oss, steps, stack, or key(s) and value(s).");
        }

        args.settings.remove("oss");
        args.settings.remove("steps");
        args.settings.remove("stack");

        final Proof proof = state().getProof();

        StrategyProperties newProps =
            proof.getSettings().getStrategySettings().getActiveStrategyProperties();

        if (args.oneStepSimplification != null) {
            newProps.setProperty(StrategyProperties.OSS_OPTIONS_KEY,
                args.oneStepSimplification ? StrategyProperties.OSS_ON
                        : StrategyProperties.OSS_OFF);
            JavaStrategy.updateStrategySettings(proof, newProps);
            OneStepSimplifier.refreshOSS(proof);
        }

        final Integer proofSteps = args.proofSteps;
        if (proofSteps != null) {
            state().setMaxAutomaticSteps(proofSteps);
        }

        final String stackAction = args.stackAction;
        if (stackAction != null) {
            ArrayList<StrategyProperties> stack = Objects.requireNonNull(
                state().getUserData().putIfAbsent(USER_DATA_SETTINGS_STACK, ArrayList::new),
                "Could not obtain the settings stack");
            switch (stackAction) {
                case "push":
                    stack.addLast(newProps.clone());
                    break;
                case "pop":
                    // TODO sensible error if empty
                    var resetProps = stack.removeLast();
                    updateStrategySettings(state(), resetProps);
                    break;
                default:
                    throw new IllegalArgumentException("stack must be either push or pop.");
            }
        } else if (args.userKey != null) {
            String[] kv = args.userKey.split(":", 2);
            if (kv.length != 2) {
                throw new IllegalArgumentException(
                    "userData must be of the form key:value. Use userData:\"myKey:myValue\".");
            }
            state().getUserData().set(new Property<>("user." + kv[0]), kv[1]);
        } else {
            throw new IllegalArgumentException(
                "You have to set oss, steps, stack, or key(s) and value(s).");
        }

        if (proofSteps != null) {
            state().setMaxAutomaticSteps(proofSteps);
        }

        for (var entry : args.settings.entrySet()) {
            var key = entry.getKey();
            var value = entry.getValue();

            if (!newProps.containsKey(key)) {
                throw new ScriptException("Unknown setting key: " + key);
            }
            newProps.setProperty(key, value);
        }

        updateStrategySettings(state(), newProps);
    }

    /*
     * NOTE (DS, 2020-04-08): You have to update most importantly the strategy's strategy
     * properties. It does not suffice to update the proof's properties. Otherwise, changes are
     * displayed, but have no effect after a proof has already been started. For this, the following
     * quite complicated implementation, which is inspired by StrategySelectionView.
     */

    protected static void updateStrategySettings(EngineState state, StrategyProperties p) {
        final Proof proof = state.getProof();
        final Strategy<Goal> strategy = Objects.requireNonNull(getStrategy(state, p),
            "No strategy could be found for the given properties");

        ProofSettings.DEFAULT_SETTINGS.getStrategySettings().setStrategy(strategy.name());
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings().setActiveStrategyProperties(p);

        proof.getSettings().getStrategySettings().setStrategy(strategy.name());
        proof.getSettings().getStrategySettings().setActiveStrategyProperties(p);

        proof.setActiveStrategy(strategy);
    }

    // null means "not applicable" here
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    private static Strategy<Goal> getStrategy(EngineState state, StrategyProperties properties) {
        final Profile profile = state.getProof().getServices().getProfile();
        final Proof proof = state.getProof();

        //
        for (StrategyFactory s : profile.supportedStrategies()) {
            if (Objects.requireNonNull(state.getProof().getActiveStrategy(),
                "No active strategy").name().equals(s.name())) {
                return s.create(proof, properties);
            }
        }

        // (DS, 2020-04-08) This should not happen -- we already have a proof with that
        // strategy, there should be a factory for it.
        assert false;
        return null;
    }

    @Override
    public String getName() {
        return "set";
    }

    public static class Parameters {

        @Documentation("Enable/disable one-step simplification")
        @Option(value = "oss")
        public @Nullable Boolean oneStepSimplification;

        @Documentation("Maximum number of proof steps")
        @Option(value = "steps")
        public @Nullable Integer proofSteps;

        @Documentation("key-value pairs to set")
        @OptionalVarargs
        public Map<String, String> settings = HashMap.newHashMap(0);

        @Documentation("Push or pop the current settings to/from a stack of settings (mostly used internally)")
        @Option(value = "stack")
        public @Nullable String stackAction;

        @Documentation("Set user-defined key-value pair (Syntax: userData:\"key:value\")")
        @Option(value = "userData")
        public @Nullable String userKey;

    }
}
