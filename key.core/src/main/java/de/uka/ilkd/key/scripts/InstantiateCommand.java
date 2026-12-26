/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Quantifier;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.RuleAppIndex;
import de.uka.ilkd.key.rule.PosTacletApp;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.scripts.meta.Documentation;
import de.uka.ilkd.key.scripts.meta.Flag;
import de.uka.ilkd.key.scripts.meta.Option;

import org.key_project.logic.Name;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.Term;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static org.key_project.prover.indexing.RuleAppIndexMode.INTERACTIVE;

/**
 * instantiate var=a occ=2 with="a_8" hide
 * <p>
 * instantiate formula="\forall int a; phi(a)" with="a_8"
 *
 * @author mulbrich
 */
public class InstantiateCommand extends AbstractCommand {

    public InstantiateCommand() {
        super(Parameters.class);
    }

    @Override
    public void execute(ScriptCommandAst args) throws ScriptException, InterruptedException {
        var params = state().getValueInjector().inject(new Parameters(), args);

        Goal goal = state().getFirstOpenAutomaticGoal();

        if ((params.var == null) == (params.formula == null)) {
            throw new ScriptException("One of 'var' or 'formula' must be specified");
        }

        if (params.var != null) {
            computeFormula(params, goal);
        }

        assert params.formula != null;

        TacletApp theApp = findTacletApp(params, state());
        if (theApp == null) {
            throw new ScriptException("No taclet application found");
        }

        SchemaVariable sv = theApp.uninstantiatedVars().iterator().next();

        theApp = Objects.requireNonNull(theApp.addInstantiation(sv,
            Objects.requireNonNull(params.with, "no term to instantiate with"),
            true /* ??? */, state().getProof().getServices()),
            "could not add the instantiation");

        theApp = Objects.requireNonNull(theApp.tryToInstantiate(state().getProof().getServices()),
            "could not instantiate the taclet application");

        Goal g = state().getFirstOpenAutomaticGoal();
        g.apply(theApp);
    }

    private @Nullable TacletApp findTacletApp(Parameters p, EngineState state)
            throws ScriptException {
        ImmutableList<TacletApp> allApps = findAllTacletApps(p, state);
        TacletApp matchingApp = filterList(p, allApps);

        if (matchingApp == null) {
            throw new ScriptException("No matching applications.");
        }

        return matchingApp;
    }

    private ImmutableList<TacletApp> findAllTacletApps(Parameters p, EngineState state)
            throws ScriptException {
        boolean hide = p.hide;


        String rulename;
        if (Objects.requireNonNull(p.formula, "formula must be given").op() == Quantifier.ALL) {
            rulename = "allLeft" + (hide ? "Hide" : "");
        } else {
            rulename = "exRight" + (hide ? "Hide" : "");
        }

        Proof proof = state.getProof();
        Services services = proof.getServices();
        TacletFilter filter = new TacletNameFilter(rulename);
        Goal g = state.getFirstOpenAutomaticGoal();
        RuleAppIndex index = g.ruleAppIndex();

        ImmutableList<TacletApp> allApps = ImmutableList.nil();
        final JTerm pFormula = p.formula;
        for (SequentFormula sf : g.node().sequent().antecedent()) {
            if (pFormula != null
                    && !(RENAMING_TERM_PROPERTY.equalsModThisProperty(sf.formula(), pFormula))) {
                continue;
            }
            allApps = allApps.append(index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), true), services, INTERACTIVE));
        }

        for (SequentFormula sf : g.node().sequent().succedent()) {
            if (pFormula != null
                    && !(RENAMING_TERM_PROPERTY.equalsModThisProperty(sf.formula(), pFormula))) {
                continue;
            }
            allApps = allApps.append(index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), false), services, INTERACTIVE));
        }

        return allApps;
    }

    /*
     * Filter those apps from a list that are according to the parameters.
     */
    private @Nullable TacletApp filterList(Parameters p, ImmutableList<TacletApp> list) {
        for (TacletApp tacletApp : list) {
            if (tacletApp instanceof PosTacletApp pta) {
                JTerm term = (JTerm) pta.posInOccurrence().subTerm();
                if (RENAMING_TERM_PROPERTY.equalsModThisProperty(term,
                    Objects.requireNonNull(p.formula, "formula must be given"))) {
                    return pta;
                }
            }
        }
        return null;
    }

    private void computeFormula(Parameters params, Goal goal) throws ScriptException {
        Node n = goal.node();
        Sequent seq = n.sequent();
        int occ = params.occ;
        for (SequentFormula form : seq.antecedent().asList()) {
            var term = form.formula();
            var stripped = stripUpdates(term);
            if (stripped.op() == Quantifier.ALL) {
                String varName = stripped.boundVars().get(0).name().toString();
                if (Objects.equals(params.var, varName)) {
                    occ--;
                    if (occ == 0) {
                        params.formula = (JTerm) term;
                        return;
                    }
                }
            }
        }

        for (SequentFormula form : seq.succedent().asList()) {
            var term = form.formula();
            var stripped = stripUpdates(term);
            if (stripped.op() == Quantifier.EX) {
                String varName = stripped.boundVars().get(0).name().toString();
                if (Objects.equals(params.var, varName)) {
                    occ--;
                    if (occ == 0) {
                        params.formula = (JTerm) term;
                        return;
                    }
                }
            }
        }

        throw new ScriptException(
            "Variable '%s' has no occurrence no. '%d'.".formatted(params.var, params.occ));
    }

    private Term stripUpdates(Term term) {
        while (term.op() == UpdateApplication.UPDATE_APPLICATION) {
            term = term.sub(1);
        }
        return term;
    }

    /*
     * public Parameters createArguments(EngineState state, Map<String, String> args) throws
     * ScriptException { Parameters params = new Parameters();
     *
     * // // var="a" params.var = args.get("var");
     *
     * // // formula="toplevel formula in which it appears" // formula="\forall int a; phi(a)"
     * String formStr = args.get("formula"); if (formStr != null) { try { params.formula =
     * toTerm(proof, state, formStr, Sort.FORMULA); } catch (Exception e) { throw new
     * ScriptException(e); } }
     *
     * // // occurrence number; String occStr = args.get("occ"); if (occStr != null) { try {
     * params.occ = Integer.parseInt(occStr); } catch (NumberFormatException e) { throw new
     * ScriptException(e); } }
     *
     * // // instantiation String withStr = args.get("with"); if (withStr != null) { try {
     * params.with = toTerm(proof, state, withStr, null); } catch (ParserException e) { throw new
     * ScriptException(e); } } else { throw new ScriptException("'with' must be specified"); }
     *
     * // // hide params.hide = args.containsKey("#2") && args.get("#2").equals("hide");
     *
     * return params; }
     */
    @Override
    public String getName() {
        return "instantiate";
    }

    @Documentation(category = "Fundamental",
        value = """
                Instantiate a universally quantified formula (in the antecedent;
                or an existentially quantified formula in succedent) by a term.
                One of `var` or `formula` must be specified. If `var` is given, the formula is determined by looking for
                a particular occurrence of a quantifier over that variable name.
                If `formula` is given, that quantified formula is used directly.
                `with` must be specified.

                #### Examples:

                * `instantiate var:a occ:2 with:a_8 hide`
                * `instantiate formula:"\\forall int a; phi(a)" with="a_8"`
                """)
    public static class Parameters {
        @Documentation("The toplevel quantified formula to instantiate. Placeholder matching symbols can be used.")
        @Option(value = "formula")
        public @Nullable JTerm formula;

        @Documentation("The name of the bound variable to instantiate.")
        @Option(value = "var")
        public @Nullable String var;

        @Documentation("The occurrence number of the quantifier over 'var' in the sequent starting at 1. Default is 1.")
        @Option(value = "occ")
        public int occ = 1;

        @Documentation("If given, the rule used for instantiation is the one that hides the instantiated formula to "
            + "prevent it from being used for further automatic proof steps.")
        @Flag("hide")
        public boolean hide;

        @Documentation("The term to instantiate the bound variable with. Must be given.")
        @Option(value = "with")
        public @MonotonicNonNull JTerm with;
    }

    private static class TacletNameFilter extends TacletFilter {

        private final Name rulename;

        public TacletNameFilter(String rulename) {
            this.rulename = new Name(rulename);
        }

        @Override
        protected boolean filter(Taclet taclet) {
            return taclet.name().equals(rulename);
        }

    }

}
