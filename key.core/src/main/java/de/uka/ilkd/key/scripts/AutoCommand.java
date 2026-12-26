/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.HashMap;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.control.AbstractProofControl;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.prover.impl.AutoProvers;
import de.uka.ilkd.key.scripts.meta.*;
import de.uka.ilkd.key.settings.StrategySettings;
import de.uka.ilkd.key.strategy.FocussedBreakpointRuleApplicationManager;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.engine.ProofSearchInformation;
import org.key_project.prover.engine.ProverCore;
import org.key_project.prover.strategy.RuleApplicationManager;
import org.key_project.prover.strategy.Strategy;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.strategy.StrategyProperties.*;

/**
 * The AutoCommand invokes the automatic strategy "Auto".
 * <p>
 * See documentation of {@link Parameters} for more information.
 *
 * @author Mattias Ulbrich
 * @author Alexander Weigl
 */
@NullMarked
public class AutoCommand extends AbstractCommand {

    public AutoCommand() {
        super(Parameters.class);
    }

    @Override
    public String getName() {
        return "auto";
    }

    @Override
    public void execute(ScriptCommandAst args) throws ScriptException, InterruptedException {
        var arguments = state().getValueInjector().inject(new AutoCommand.Parameters(), args);
        final Services services = state().getProof().getServices();
        final Profile profile = services.getProfile();

        // Create the rule application engine via AutoProvers: the script `auto` command is plain
        // automode, so it honours the selected prover mode (single- or multi-core).
        final ProverCore<Goal> applyStrategy =
            AutoProvers.create(profile.<Goal>getSelectedGoalChooserBuilder().create(),
                profile);

        // find the targets
        final ImmutableList<Goal> goals;
        if (arguments.onAllOpenGoals) {
            goals = state().getProof().openGoals();
        } else {
            final Goal goal = state().getFirstOpenAutomaticGoal();
            goals = ImmutableList.<Goal>singleton(goal);

            if (arguments.matches != null || arguments.breakpoint != null) {
                setupFocussedBreakpointStrategy( //
                    java.util.Objects.requireNonNull(arguments.matches),
                    java.util.Objects.requireNonNull(arguments.breakpoint), goal, applyStrategy,
                    services);
            }
        }

        // set the max number of steps if given
        int oldNumberOfSteps = state().getMaxAutomaticSteps();
        if (arguments.maxSteps > 0) {
            state().setMaxAutomaticSteps(arguments.maxSteps);
        }

        // set model search if given
        StrategyProperties activeStrategyProperties =
            state().getProof().getSettings().getStrategySettings().getActiveStrategyProperties();

        Map<String, OriginalValue> orgValues = prepareOriginalValues();
        for (var entry : args.namedArgs().entrySet()) {
            OriginalValue ov = orgValues.get(entry.getKey());
            if (ov != null) {
                ov.oldValue = activeStrategyProperties.getProperty(ov.settingName);
                String key = state().getValueInjector().convert(entry.getValue(), String.class);
                String value = ov.stringMap.get(key);
                if (value == null) {
                    throw new ScriptException("Invalid value for " + entry.getKey() + ": " + key);
                }
                activeStrategyProperties.setProperty(ov.settingName, value);
            }
        }

        SetCommand.updateStrategySettings(state(), activeStrategyProperties);

        final Strategy<Goal> originalStrategy =
            java.util.Objects.requireNonNull(state).getProof().getActiveStrategy();
        final String additionalRules = arguments.additionalRules;
        if (additionalRules != null) {
            state().getProof().setActiveStrategy(
                new AdditionalRulesStrategy(java.util.Objects.requireNonNull(originalStrategy),
                    additionalRules, false));
        }
        final String onlyRules = arguments.onlyRules;
        if (onlyRules != null) {
            state().getProof().setActiveStrategy(
                new AdditionalRulesStrategy(java.util.Objects.requireNonNull(originalStrategy),
                    onlyRules, true));
        }

        // Give some feedback
        applyStrategy.addProverTaskObserver(
            Objects.requireNonNull(uiControl, "user interface control is not set"));

        // start actual autoprove
        try {
            final Proof proof = state().getProof();
            final ProofSearchInformation<Goal> result;
            if (arguments.onAllOpenGoals) {
                final StrategySettings strategySettings = proof.getSettings().getStrategySettings();
                result = applyStrategy.startEach(proof, goals, strategySettings.getMaxSteps(),
                    strategySettings.getTimeout());
            } else {
                result = applyStrategy.start(proof, goals);
            }
            if (result.isError()) {
                throw new ScriptException("Proof search failed: " + result.getException(),
                    Objects.requireNonNull(result.getException(),
                        "proof search exception is missing"));
            }
            if (applyStrategy.hasBeenInterrupted()) {
                throw new InterruptedException();
            }
        } finally {
            state().setMaxAutomaticSteps(oldNumberOfSteps);
            for (OriginalValue ov : orgValues.values()) {
                if (ov.oldValue != null) {
                    activeStrategyProperties.setProperty(ov.settingName, ov.oldValue);
                }
            }
            state().getProof()
                    .setActiveStrategy(java.util.Objects.requireNonNull(originalStrategy));
            SetCommand.updateStrategySettings(state(), activeStrategyProperties);
        }
    }

    private Map<String, OriginalValue> prepareOriginalValues() {
        var res = new HashMap<String, OriginalValue>();
        // Deprecated: Will be removed soon
        res.put("modelSearch",
            new OriginalValue(NON_LIN_ARITH_OPTIONS_KEY, NON_LIN_ARITH_COMPLETION,
                NON_LIN_ARITH_DEF_OPS));
        res.put("arithmetic",
            new OriginalValue(NON_LIN_ARITH_OPTIONS_KEY,
                Map.of("basic", NON_LIN_ARITH_NONE, "defOps",
                    NON_LIN_ARITH_DEF_OPS, "modelsearch", NON_LIN_ARITH_COMPLETION)));
        res.put("expandQueries",
            new OriginalValue(QUERYAXIOM_OPTIONS_KEY, QUERYAXIOM_ON, QUERYAXIOM_OFF));
        res.put("classAxioms",
            new OriginalValue(CLASS_AXIOM_OPTIONS_KEY, CLASS_AXIOM_FREE, CLASS_AXIOM_OFF));
        res.put("dependencies", new OriginalValue(DEP_OPTIONS_KEY, DEP_ON, DEP_OFF));
        // ... add further (boolean for the moment) settings here.
        return res;
    }

    /**
     * Sets up a focused automatic strategy. Focus is on the sequent formula matching the
     * matchesRegEx (may be null if only a breakpoint is given).
     *
     * @param maybeMatchesRegEx The RegEx which should match on the sequent formula to focus, or
     *        null if only a breakpoint is given.
     * @param breakpointArg An optional breakpoint argument.
     * @param goal The {@link Goal} to apply the strategy on, needed for the rule* application
     *        manager.
     * @param proverCore The {@link ProverCore}, needed for resetting the strategy* afterward.
     * @param services The {@link Services} object.
     * @throws ScriptException
     */
    private void setupFocussedBreakpointStrategy(final String maybeMatchesRegEx,
            final String breakpointArg, final Goal goal, final ProverCore<Goal> proverCore,
            final Services services) throws ScriptException {
        final var focus =
            MacroCommand.extractMatchingPio(goal.node().sequent(), maybeMatchesRegEx, services);

        final RuleApplicationManager<Goal> realManager = //
            Objects.requireNonNull(goal.getRuleAppManager(),
                "goal rule application manager is not set");
        goal.setRuleAppManager(null);

        final RuleApplicationManager<Goal> focusManager = //
            new FocussedBreakpointRuleApplicationManager(realManager, goal, focus, breakpointArg);
        goal.setRuleAppManager(focusManager);

        proverCore.addProverTaskObserver(
            new AbstractProofControl.FocussedAutoModeTaskListener(
                Objects.requireNonNull(services.getProof(),
                    "proof is not available from the services")));
    }

    @Documentation(category = "Fundamental", value = """
            The AutoCommand invokes the automatic strategy "Auto" of KeY (which is also launched by
            when clicking the "Auto" button in the GUI).
            It can be used to try to automatically prove the current goal.
            Use with care, as this command may leave the proof in a incomprehensible state
            with many open goals.

            Use the command with "close" to make sure the command succeeds for fails without
            changes.""")
    public static class Parameters implements ValueInjector.VerifyableParameters {
        // @ TODO Deprecated with the higher order proof commands?
        @Flag(value = "all")
        @Documentation("*Deprecated*. Apply the strategy on all open goals. There is a better syntax for that now.")
        public boolean onAllOpenGoals = false;

        @Option(value = "steps")
        @Documentation("The maximum number of proof steps to be performed.")
        public int maxSteps = -1;

        /**
         * Run on formula matching the given regex
         */
        @Option(value = "matches")
        @Documentation("Run on the formula matching the given regex.")
        public @Nullable String matches = null;

        /**
         * Run on formula matching the given regex
         */
        @Option(value = "breakpoint")
        @Documentation("When doing symbolic execution by auto, this option can be used to set a Java statement at which "
            +
            "symbolic execution has to stop.")
        public @Nullable String breakpoint = null;

        @Flag(value = "modelsearch")
        @Deprecated
        @Documentation("Deprecated. Use arithmetic=modelsearch instead.")
        public boolean modelSearch;

        @Option(value = "arithmetic")
        @Documentation("""
                Specify the arithmetic strategy to handle division and modulo operations:
                - *`basic`: Basic arithmetic support:
                  - Simplification of polynomial expressions
                  - Computation of Gröbner Bases for polynomials in the antecedent
                  - (Partial) Omega procedure for handling linear inequations
                - *`defOps`*: Automatically expand defined symbols like: `/`, `%`, `jdiv`, `jmod` ..., `int_RANGE`, ...
                In addition, inequations are multiplied with each other where the product is bounded by an existing
                inequation (restricted such that termination is guaranteed).
                - *`modelsearch`*: Support for non-linear inequations and model search. In addition, this performs
                (a) multiplication of inequations with each other and (b) systematic case distinctions (cuts).
                This method is guaranteed to find counterexamples for invalid goals that only contain polynomial
                (in)equations. Such counterexamples turn up as trivially unprovable goals. It is also able to prove many
                more valid goals involving (in)equations, but will in general not terminate on such goals.
                """)
        public @Nullable String arithmetic;

        @Flag(value = "expandQueries")
        @Documentation("Automatically expand occurrences of query symbols using additional modalities on the sequent.")
        public boolean expandQueries;

        @Flag(value = "classAxioms")
        @Documentation("""
                Enable automatic and eager expansion of symbols. This expands class invariants, model methods and
                fields and invariants quite eagerly. May be an enabler (if a few definitions need to expanded),
                may be a showstopper (if expansion increases the complexity on the sequent too much).""")
        public boolean classAxioms;

        @Flag(value = "dependencies")
        @Documentation("""
                Enable dependency reasoning. In modular reasoning, the value of symbols may stay the same, \
                without that its definition is known. May be an enabler, may be a showstopper.""")
        public boolean dependencies;

        @Option(value = "add")
        @Documentation("""
                Additional rules to be used by the auto strategy. The rules have to be given as a
                comma-separated list of rule names and rule set names. Each entry can be assigned to a priority
                (high, low, medium or a natural number) using an equals sign.
                Cannot be combined with the 'only' parameter.
                """)
        public @Nullable String additionalRules;

        @Option(value = "only")
        @Documentation("""
                Limit the rules to be used by the auto strategy. The rules have to be given as a
                comma-separated list of rule names and rule set names. Each entry can be assigned to a priority
                (high, low, medium or a natural number) using an equals sign.
                All rules application which do not match the given names will be disabled.
                Cannot be combined with the 'add' parameter.
                """)
        public @Nullable String onlyRules;

        @Override
        public void verifyParameters() throws IllegalArgumentException, InjectionException {
            if (onlyRules != null && additionalRules != null) {
                throw new InjectionException("Parameters 'add' and 'only' are mutually exclusive.");
            }
        }
    }

    private static final class OriginalValue {
        private final String settingName;
        private final Map<String, String> stringMap;
        private @Nullable String oldValue;

        private OriginalValue(String settingName, String trueValue, String falseValue) {
            this(settingName, Map.of("true", trueValue, "false", falseValue));
        }

        private OriginalValue(String settingName, Map<String, String> stringMap) {
            this.settingName = settingName;
            this.stringMap = stringMap;
        }

        @Override
        public String toString() {
            return "OriginalValue{" +
                "settingName='" + settingName + '\'' +
                ", stringMap=" + stringMap +
                ", oldValue='" + oldValue + '\'' +
                '}';
        }
    }
}
