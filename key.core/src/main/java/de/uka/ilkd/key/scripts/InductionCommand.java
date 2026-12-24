/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.List;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.scripts.meta.Argument;
import de.uka.ilkd.key.scripts.meta.Documentation;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;

/**
 * Script command {@code induction}: applies {@code int_induction} to the current goal.
 * <p>
 * The induction variable is inferred from the property (the {@code nv} of {@code int_induction}
 * occurs in the property {@code b}); the three branches (base, step, use) are then available for
 * {@code auto} or further rules.
 */
public class InductionCommand extends AbstractCommand {
    private static final Name INDUCTION_TACLET_NAME = new Name("int_induction");

    public InductionCommand() {
        super(Parameters.class);
    }

    @Override
    public String getName() {
        return "induction";
    }

    @Override
    public List<String> getAliases() {
        return List.of(getName());
    }

    @Override
    public void execute(ScriptCommandAst arguments) throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), arguments);
        execute(state(), args);
    }

    static void execute(EngineState state, Parameters args) throws ScriptException {
        Taclet taclet = state.getProof().getEnv().getInitConfigForEnvironment()
                .lookupActiveTaclet(INDUCTION_TACLET_NAME);
        if (taclet == null) {
            throw new ScriptException(
                "The taclet '" + INDUCTION_TACLET_NAME + "' is not available");
        }

        var services = state.getProof().getServices();
        TacletApp app = NoPosTacletApp.createNoPosTacletApp(taclet);
        JTerm property = services.getTermBuilder().convertToFormula(args.formula);
        boolean instantiated = false;
        for (SchemaVariable sv : app.uninstantiatedVars()) {
            if ("b".equals(sv.name().toString())) {
                app = app.addCheckedInstantiation(sv, property, services, true);
                instantiated = true;
            }
        }
        if (!instantiated) {
            throw new ScriptException(
                "Could not instantiate " + INDUCTION_TACLET_NAME
                    + ": no schema variable 'b' found");
        }
        TacletApp complete = app.tryToInstantiate(services);
        if (complete == null || !complete.completeExceptSkolemConstants()) {
            throw new ScriptException("Could not complete " + INDUCTION_TACLET_NAME
                + "; make sure the property contains the induction variable");
        }
        state.getFirstOpenAutomaticGoal().apply(complete);
    }

    @Documentation(category = "Tactics", value = """
            Applies the integer induction rule `int_induction` to the current goal, producing the
            base case, the step case and the use case. The `formula` is the induction property; the
            induction variable is inferred from it.
            """)
    public static class Parameters {
        @Argument(0)
        @Documentation("The induction property (the schema variable b of int_induction).")
        public @MonotonicNonNull JTerm formula;
    }
}
