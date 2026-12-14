/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.NoSuchElementException;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.FindTaclet;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.PosTacletApp;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.scripts.meta.Argument;
import de.uka.ilkd.key.scripts.meta.Documentation;

import org.key_project.logic.Name;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;

/**
 * The {@code use_lemma} proof-script command: adds the contract of a JML {@code \\lemma} (or the
 * contract of a model method) as an assumption to the current goal.
 * <p>
 * The lemma invocation is first introduced as an equality via the {@code intro} taclet, and the
 * contract axiom of the invoked method is then applied to it, which adds the lemma's
 * postcondition (instantiated with the arguments) to the antecedent.
 */
public class UseLemmaCommand extends AbstractCommand {
    private static final Name INTRO_TACLET_NAME = new Name("intro");

    public UseLemmaCommand() {
        super(Parameters.class);
    }

    @Override
    public String getName() {
        return "use_lemma";
    }

    @Override
    public void execute(ScriptCommandAst arguments) throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), arguments);
        execute(state(), args);
    }

    static void execute(EngineState state, Parameters args) throws ScriptException {
        var intro = state.getProof().getEnv().getInitConfigForEnvironment()
                .lookupActiveTaclet(INTRO_TACLET_NAME);
        TacletApp app = NoPosTacletApp.createNoPosTacletApp(intro);

        // Explicitly instantiate the skolem with the concrete sort of the term (e.g. boolean),
        // then instantiate the schema variable "t" with the provided lemma call.
        var services = state.getProof().getServices();
        SchemaVariable sk = getSV(app, "sk");
        SchemaVariable t = getSV(app, "t");

        app = app.createSkolemConstant("use_lemma_sk", sk, args.term.sort(), true,
            state.getFirstOpenAutomaticGoal());
        app = app.addCheckedInstantiation(t, args.term, services, true);

        Goal goalAfterIntro = state.getFirstOpenAutomaticGoal();
        ImmutableList<Goal> afterIntro = goalAfterIntro.apply(app);
        Goal workGoal = afterIntro.head();

        // Identify the added equality sequent formula and apply the contract axiom of the lemma
        // to its left-hand term.
        SequentFormula eqFormula = workGoal.sequent().getFormulaByNr(1);
        var posLeftTerm = new PosInOccurrence(eqFormula, PosInTerm.getTopLevel().down(0), true);

        TacletFilter contractAxiomFilter = new TacletFilter() {
            @Override
            protected boolean filter(org.key_project.prover.rules.Taclet taclet) {
                return taclet.name().toString().startsWith("Contract_axiom_for_");
            }
        };
        var matchingApps =
            workGoal.ruleAppIndex().getTacletAppAtAndBelow(contractAxiomFilter, posLeftTerm,
                services);
        if (matchingApps.isEmpty()) {
            throw new ScriptException(
                "No applicable Contract_axiom_for_* rule found at the lemma/method call term.");
        }
        TacletApp contractApp = matchingApps.head();
        var completedContractApp = contractApp.tryToInstantiate(services);
        if (completedContractApp != null) {
            contractApp = completedContractApp;
        }
        ImmutableList<Goal> afterContract = workGoal.apply(contractApp);

        // Hide the equality introduced above again.
        if (afterContract != null && !afterContract.isEmpty()) {
            for (Goal g2 : afterContract) {
                try {
                    SequentFormula changed = identifyAddedOrModifiedSequentFormula(g2);
                    hideAntecedentFormula(g2, changed);
                } catch (Exception ignore) {
                    // best-effort hiding; skip if not identifiable
                }
            }
        } else {
            hideAntecedentFormula(workGoal, eqFormula);
        }
    }

    private static SchemaVariable getSV(TacletApp app, String name) throws ScriptException {
        for (SchemaVariable sv : app.uninstantiatedVars()) {
            if (sv.name().toString().equals(name)) {
                return sv;
            }
        }
        throw new ScriptException("intro taclet: schema variable '" + name + "' not found");
    }

    private static SequentFormula identifyAddedOrModifiedSequentFormula(Goal goal) {
        var changes =
            goal.node().getNodeInfo().getSequentChangeInfo().getSemisequentChangeInfo(false);
        var added = changes.addedFormulas();
        if (!added.isEmpty()) {
            return added.get(0);
        }
        var modified = changes.modifiedFormulas();
        if (!modified.isEmpty()) {
            return modified.get(0).newFormula();
        }
        throw new NoSuchElementException(
            "Cannot identify added or modified sequent formula after intro.");
    }

    private static void hideAntecedentFormula(Goal g, SequentFormula toHide) {
        var tac = g.proof().getEnv().getInitConfigForEnvironment()
                .lookupActiveTaclet(new Name("hide_left"));
        var pio = new PosInOccurrence(toHide, PosInTerm.getTopLevel(), true);
        TacletApp app = PosTacletApp.createPosTacletApp((FindTaclet) tac,
            SVInstantiations.EMPTY_SVINSTANTIATIONS, pio, g.proof().getServices());
        SchemaVariable sv = app.uninstantiatedVars().iterator().next();
        app = app.addCheckedInstantiation(sv, (JTerm) toHide.formula(),
            g.proof().getServices(), true);
        g.apply(app);
    }

    @Documentation(category = "Fundamental", value = """
            Invokes a JML lemma (or a model method) by adding its contract, instantiated with
            the given arguments, as an assumption to the current goal. The argument is the lemma
            invocation, e.g. `use_lemma nospace(x);`.
            """)
    public static class Parameters {
        @Argument
        @Documentation("The lemma invocation")
        public @MonotonicNonNull JTerm term;
    }
}
