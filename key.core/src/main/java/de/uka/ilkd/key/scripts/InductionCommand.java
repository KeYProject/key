/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.scripts.meta.Argument;
import de.uka.ilkd.key.scripts.meta.Documentation;
import de.uka.ilkd.key.scripts.meta.Option;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.Nullable;

/**
 * Script command {@code induction}: applies {@code int_induction_imp} to the current goal.
 * <p>
 * The induction variable is either introduced explicitly (option {@code var}) or inferred from the
 * property (the {@code nv} of {@code int_induction_imp} occurs in the property {@code b}); the
 * three branches (base, step, use) are then available for {@code auto} or further rules.
 * <p>
 * The variant {@code int_induction_imp} is used instead of {@code int_induction} because its step
 * case states the induction hypothesis as a chain of implications, which lets scripts access the
 * hypothesis as a top-level formula (three {@code impRight} applications) instead of forcing a
 * case split on a conjunction.
 */
public class InductionCommand extends AbstractCommand {
    private static final Name INDUCTION_TACLET_NAME = new Name("int_induction_imp");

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
        Goal goal = state.getFirstOpenAutomaticGoal();
        LogicVariable inductionVariable = null;
        if (args.var != null) {
            inductionVariable = ensureIntegerVariable(goal, args.var, services);
        }
        JTerm property =
            services.getTermBuilder().convertToFormula(state.toTerm(args.formula, null));
        TacletApp app = NoPosTacletApp.createNoPosTacletApp(taclet);
        boolean instantiated = false;
        for (SchemaVariable sv : app.uninstantiatedVars()) {
            if ("b".equals(sv.name().toString())) {
                app = app.addCheckedInstantiation(sv, property, services, true);
                instantiated = true;
            } else if (inductionVariable != null && "nv".equals(sv.name().toString())) {
                app = app.addCheckedInstantiation(sv,
                    services.getTermBuilder().var(inductionVariable), services, true);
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
        goal.apply(complete);
    }

    /**
     * Makes a free integer variable with the given name available in the goal's namespaces, so
     * that the induction property can refer to the induction variable by name. An existing free
     * integer variable of that name is reused.
     *
     * @return the free variable of the given name
     */
    private static LogicVariable ensureIntegerVariable(Goal goal, String name, Services services)
            throws ScriptException {
        var variableNamespace = goal.getLocalNamespaces().variables();
        var existing = variableNamespace.lookup(new Name(name));
        if (existing instanceof LogicVariable
                && existing.sort() == services.getTypeConverter().getIntegerLDT().targetSort()) {
            return (LogicVariable) existing;
        }
        if (existing != null) {
            throw new ScriptException("There is already a variable '" + name
                + "' which is not a free variable of sort int; choose a different name");
        }
        var created = new LogicVariable(new Name(name),
            services.getTypeConverter().getIntegerLDT().targetSort());
        variableNamespace.add(created);
        return created;
    }

    @Documentation(category = "Tactics", value = """
            Applies the integer induction rule `int_induction_imp` to the current goal, producing
            the base case, the step case and the use case. The `formula` is the induction property.
            If `var` is given, a fresh free integer variable of that name is made available and the
            property is parsed against the goal's namespaces, so it can refer to the induction
            variable by that name; otherwise the induction variable is inferred from the property.
            """)
    public static class Parameters {
        @Argument(0)
        @Documentation("The induction property (the schema variable b of int_induction_imp).")
        public @MonotonicNonNull String formula;

        @Option("var")
        @Documentation("Name of the induction variable to introduce (a free variable of sort int).")
        public @Nullable String var;
    }
}
