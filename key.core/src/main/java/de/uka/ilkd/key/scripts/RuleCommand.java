/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.*;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.proof.BuiltInRuleAppIndex;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.RuleAppIndex;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.mgt.ProofEnvironment;
import de.uka.ilkd.key.rule.*;
import de.uka.ilkd.key.scripts.meta.Argument;
import de.uka.ilkd.key.scripts.meta.Documentation;
import de.uka.ilkd.key.scripts.meta.Option;
import de.uka.ilkd.key.scripts.meta.OptionalVarargs;

import org.key_project.logic.Name;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.Term;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.rules.instantiation.AssumesFormulaInstantiation;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.IrrelevantTermLabelsProperty.IRRELEVANT_TERM_LABELS_PROPERTY;
import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static org.key_project.prover.indexing.RuleAppIndexMode.INTERACTIVE;

/**
 * Command that applies a calculus rule All parameters are passed as strings and converted by the
 * command. The parameters are:
 * <ol>
 * <li>#2 = <String>rule name</String></li>
 * <li>on= key.core.logic.Term on which the rule should be applied to as String (find part of the
 * rule)</li>
 * <li>formula= toplevel formula in which term appears in</li>
 * <li>occ = occurrence number</li>
 * <li>inst_= instantiation</li>
 * </ol>
 */
public class RuleCommand extends AbstractCommand {

    public RuleCommand() {
        super(Parameters.class);
    }

    @Override
    public String getName() {
        return "rule";
    }

    @Override
    public void execute(ScriptCommandAst params)
            throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), params);

        RuleApp theApp = makeRuleApp(args, state());
        Goal g = state().getFirstOpenAutomaticGoal();

        if (theApp instanceof TacletApp tacletApp) {

            if (!tacletApp.assumesInstantionsComplete()) {
                ImmutableList<TacletApp> ifSeqCandidates =
                    tacletApp.findIfFormulaInstantiations(g.sequent(), g.proof().getServices());

                if (ifSeqCandidates.size() == 1) {
                    theApp = ifSeqCandidates.head();
                    assert theApp != null;
                    tacletApp = (TacletApp) theApp;
                }
            }

            TacletApp completeApp =
                tacletApp.tryToInstantiate(g.proof().getServices());
            theApp = completeApp == null ? theApp : completeApp;

            if (!((TacletApp) theApp).completeExceptSkolemConstants()) {
                throw new ScriptException(
                    "Not all schema elements (variables, generic sorts) are instantiated:"
                        + tacletApp.taclet().name() + " instantiations "
                        + tacletApp.matchConditions().getInstantiations());
            }

        }
        assert theApp != null;

        g.apply(Objects.requireNonNull(theApp, "No rule application could be created"));
    }

    private @Nullable RuleApp makeRuleApp(Parameters p, EngineState state)
            throws ScriptException {

        final Proof proof = state.getProof();
        final String rulename = Objects.requireNonNull(p.rulename, "No rule name was given");
        final InitConfig initConfig =
            Objects.requireNonNull(proof.getInitConfig(), "No initial configuration");
        final Profile profile = Objects.requireNonNull(initConfig.getProfile(), "No profile");
        final Optional<BuiltInRule> maybeBuiltInRule =
            profile.getStandardRules().standardBuiltInRules().stream()
                    .filter(r -> r.name().toString().equals(rulename)).findAny();

        final ProofEnvironment env =
            Objects.requireNonNull(proof.getEnv(), "No proof environment");
        final Optional<Taclet> maybeTaclet = Optional.ofNullable(
            env.getInitConfigForEnvironment().lookupActiveTaclet(new Name(rulename)));

        if (maybeBuiltInRule.isEmpty() && maybeTaclet.isEmpty()) {
            /*
             * (DS, 2019-01-31): Might be a locally introduced taclet, e.g., by hide_left etc.
             */
            final Optional<TacletApp> maybeApp = Optional.ofNullable(
                state.getFirstOpenAutomaticGoal().indexOfTaclets().lookup(rulename));

            TacletApp app = maybeApp.orElseThrow(
                () -> new ScriptException("Taclet '" + p.rulename + "' not known."));

            if (app.taclet() instanceof FindTaclet) {
                app = findTacletApp(p, state);
            }

            return app;
        }

        if (maybeTaclet.isPresent()) {
            TacletApp theApp;
            if (maybeTaclet.get() instanceof NoFindTaclet) {
                theApp = makeNoFindTacletApp(maybeTaclet.get());
            } else {
                theApp = findTacletApp(p, state);
            }

            return instantiateTacletApp(p, state, proof, theApp);
        } else {
            IBuiltInRuleApp builtInRuleApp = builtInRuleApp(p, state, maybeBuiltInRule.get());
            if (builtInRuleApp.isSufficientlyComplete()) {
                builtInRuleApp = builtInRuleApp.forceInstantiate(state.getFirstOpenAutomaticGoal());
            }
            if (!builtInRuleApp.complete()) {
                throw new ScriptException("Could not complete " + builtInRuleApp.rule().name()
                    + " with " + builtInRuleApp);
            }
            return builtInRuleApp;
        }
    }

    private @Nullable TacletApp instantiateTacletApp(final Parameters p, final EngineState state,
            final Proof proof, final TacletApp theApp) throws ScriptException {
        TacletApp result = theApp;

        Services services = proof.getServices();
        ImmutableList<TacletApp> assumesCandidates = theApp
                .findIfFormulaInstantiations(state.getFirstOpenAutomaticGoal().sequent(), services);

        assumesCandidates = ImmutableList.fromList(filterList(services, p, assumesCandidates));

        if (assumesCandidates.isEmpty()) {
            throw new ScriptException("No \\assumes instantiation");
        } else if (assumesCandidates.size() != 1) {
            throw new ScriptException("Not a unique \\assumes instantiation");
        }

        result = Objects.requireNonNull(assumesCandidates.head(),
            "No \\assumes instantiation candidate");

        /*
         * NOTE (DS, 2019-02-22): If we change something by instantiating the app as much as
         * possible, it might happen that the match conditions (those which are not really
         * conditions, but which change the instantiations based on others that are yet to be added)
         * have to be evaluated again, since the second call to tryToInstantiate won't do this if
         * everything already has been instantiated. That's a little sad and a border case, but I
         * had that problem.
         */
        boolean recheckMatchConditions;
        {
            /*
             * (DS, 2019-01-31): Try to instantiate first, otherwise, we cannot apply taclets with
             * "\newPV", Skolem terms etc.
             */
            final TacletApp maybeInstApp = result.tryToInstantiateAsMuchAsPossible(
                services.getOverlay(state.getFirstOpenAutomaticGoal().getLocalNamespaces()));

            if (maybeInstApp != null) {
                result = maybeInstApp;
                recheckMatchConditions = true;
            } else {
                recheckMatchConditions = false;
            }
        }

        recheckMatchConditions &= !result.uninstantiatedVars().isEmpty();

        for (SchemaVariable sv : result.uninstantiatedVars()) {
            if (result.isInstantiationRequired(sv)) {
                JTerm inst = p.instantiations.get(sv.name().toString());
                if (inst == null) {
                    throw new ScriptException("missing instantiation for " + sv);
                }

                result = Objects.requireNonNull(
                    result.addInstantiation(sv, inst, true, services),
                    "could not instantiate " + sv);
            }
        }

        // try to instantiate remaining symbols
        result = result.tryToInstantiate(
            services.getOverlay(state.getFirstOpenAutomaticGoal().getLocalNamespaces()));

        if (result == null) {
            throw new ScriptException("Cannot instantiate this rule");
        }

        if (recheckMatchConditions) {
            final var appMC =
                Objects.requireNonNull(result.taclet().getMatcher(),
                    "taclet has no initialized matcher")
                        .checkConditions(result.matchConditions(), services);
            if (appMC == null) {
                return null;
            } else {
                result = result.setMatchConditions(appMC, services);
            }
        }

        return result;
    }

    private TacletApp makeNoFindTacletApp(Taclet taclet) {
        return NoPosTacletApp.createNoPosTacletApp((de.uka.ilkd.key.rule.Taclet) taclet);
    }

    private IBuiltInRuleApp builtInRuleApp(Parameters p, EngineState state, BuiltInRule rule)
            throws ScriptException {
        final List<IBuiltInRuleApp> matchingApps = //
            findBuiltInRuleApps(p, state).stream().filter(r -> r.rule().name().equals(rule.name()))
                    .toList();

        if (matchingApps.isEmpty()) {
            throw new ScriptException("No matching applications.");
        }

        if (p.occ == null || p.occ < 0) {
            if (matchingApps.size() > 1) {
                throw new ScriptException("More than one applicable occurrence");
            }

            return matchingApps.get(0);
        } else {
            if (p.occ >= matchingApps.size()) {
                throw new ScriptException("Occurrence " + p.occ
                    + " has been specified, but there are only " + matchingApps.size() + " hits.");
            }

            return matchingApps.get(p.occ);
        }
    }

    private TacletApp findTacletApp(Parameters p, EngineState state) throws ScriptException {

        ImmutableList<TacletApp> allApps = findAllTacletApps(p, state);
        List<TacletApp> matchingApps = filterList(state.getProof().getServices(), p, allApps);

        if (matchingApps.isEmpty()) {
            throw new ScriptException("No matching applications.");
        }

        if (Objects.requireNonNull(p.occ, "No occurrence number was given") < 0) {
            if (matchingApps.size() > 1) {
                // todo make a nice string here!
                throw new ScriptException("More than one applicable occurrence:\n" +
                    matchingApps.stream().map(
                        ap -> Objects
                                .requireNonNull(ap.posInOccurrence(),
                                    "No position in occurrence was given")
                                .subTerm()
                            + " " + ap.matchConditions())
                            .collect(Collectors.joining("\n")));
            }
            return matchingApps.get(0);
        } else {
            if (p.occ >= matchingApps.size()) {
                throw new ScriptException("Occurence " + p.occ
                    + " has been specified, but there are only " + matchingApps.size() + " hits.");
            }
            return matchingApps.get(p.occ);
        }
    }

    private ImmutableList<IBuiltInRuleApp> findBuiltInRuleApps(Parameters p, EngineState state)
            throws ScriptException {
        final Services services = state.getProof().getServices();
        assert services != null;

        final Goal g = state.getFirstOpenAutomaticGoal();
        final BuiltInRuleAppIndex index = g.ruleAppIndex().builtInRuleAppIndex();

        ImmutableList<IBuiltInRuleApp> allApps = ImmutableList.nil();
        for (SequentFormula sf : g.node().sequent().antecedent()) {
            if (!isSequentFormulaSearchedFor(p, sf, services)) {
                continue;
            }

            allApps = allApps.append(
                index.getBuiltInRule(g, new PosInOccurrence(sf, PosInTerm.getTopLevel(), true)));
        }

        for (SequentFormula sf : g.node().sequent().succedent()) {
            if (!isSequentFormulaSearchedFor(p, sf, services)) {
                continue;
            }

            allApps = allApps.append(
                index.getBuiltInRule(g, new PosInOccurrence(sf, PosInTerm.getTopLevel(), false)));
        }

        return allApps;
    }

    private ImmutableList<TacletApp> findAllTacletApps(Parameters p, EngineState state)
            throws ScriptException {
        Services services = state.getProof().getServices();
        assert services != null;
        final String rulename = Objects.requireNonNull(p.rulename, "No rule name was given");
        TacletFilter filter = new TacletNameFilter(rulename);
        Goal g = state.getFirstOpenAutomaticGoal();
        RuleAppIndex index = g.ruleAppIndex();

        ImmutableList<TacletApp> allApps = ImmutableList.nil();
        for (SequentFormula sf : g.node().sequent().antecedent()) {
            if (!isSequentFormulaSearchedFor(p, sf, services)) {
                continue;
            }

            allApps = allApps.append(index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), true), services, INTERACTIVE));
        }

        for (SequentFormula sf : g.node().sequent().succedent()) {
            if (!isSequentFormulaSearchedFor(p, sf, services)) {
                continue;
            }

            allApps = allApps.append(index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), false), services, INTERACTIVE));
        }

        return allApps;
    }

    /**
     * Returns true iff the given {@link SequentFormula} either matches the
     * {@link Parameters#formula} parameter or its String representation matches the
     * {@link Parameters#matches} regex. If both parameters are not supplied, always returns true.
     *
     * @param p The {@link Parameters} object.
     * @param sf The {@link SequentFormula} to check.
     * @return true if <code>sf</code> matches.
     */
    private boolean isSequentFormulaSearchedFor(Parameters p, SequentFormula sf,
            Services services) {
        Term term = sf.formula();
        final boolean satisfiesFormulaParameter =
            p.formula != null && RENAMING_TERM_PROPERTY.equalsModThisProperty(term, p.formula);

        final boolean satisfiesMatchesParameter = p.matches != null
                && formatTermString(LogicPrinter.quickPrintTerm((JTerm) sf.formula(), services))
                        .matches(".*" + p.matches + ".*");

        return (p.formula == null && p.matches == null) || satisfiesFormulaParameter
                || satisfiesMatchesParameter;
    }

    /**
     * Removes spaces and line breaks from the string representation of a term.
     *
     * @param str The string to "clean up".
     * @return The original without spaces and line breaks.
     */
    private static String formatTermString(String str) {
        return str //
                .replace("\n", " ") //
                .replace(" +", " ");
    }

    /*
     * Filter those apps from a list that are according to the parameters.
     */
    private List<TacletApp> filterList(Services services, Parameters p,
            ImmutableList<TacletApp> list) {
        List<TacletApp> matchingApps = new ArrayList<>();
        TermComparisonWithHoles matcher = p.on == null ? null : p.on.getMatcher();
        for (TacletApp tacletApp : list) {
            boolean add = true;
            if (tacletApp instanceof PosTacletApp pta) {
                add = matcher == null || matcher.matches(pta.posInOccurrence());

                for (var entry : pta.instantiations().getInstantiationMap()) {
                    final SchemaVariable sv = entry.key();
                    JTerm userInst = p.instantiations.get(sv.name().toString());
                    Object ptaInst = Objects.requireNonNull(
                        pta.instantiations().getInstantiationEntry(sv),
                        "No instantiation entry for " + sv.name())
                            .getInstantiation();

                    add &= userInst == null
                            || userInst.equalsModProperty(ptaInst, IRRELEVANT_TERM_LABELS_PROPERTY);
                }

                final ImmutableList<AssumesFormulaInstantiation> ifFormulaInstantiations =
                    tacletApp.assumesFormulaInstantiations();
                if (ifFormulaInstantiations != null) {
                    add &= checkAssumes(p, ifFormulaInstantiations, services);
                }

                if (add) {
                    matchingApps.add(pta);
                }
            }
        }
        return matchingApps;
    }

    private boolean checkAssumes(Parameters p,
            ImmutableList<AssumesFormulaInstantiation> ifFormulaInstantiations, Services services) {
        if (p.assumes == null) {
            // no "assumes" restrictions specified.
            return true;
        }

        return p.assumes.matches(ifFormulaInstantiations);
    }


    @Documentation(category = "Fundamental",
        value = """
                This command can be used to apply a calculus rule to the currently active open goal.

                #### Examples:
                - `rule cut inst_cutFormula: (a > 0)` applies the cut rule on the formula `a > 0` like the cut command.
                - `rule and_right on=(__ & __)` applies the rule `and_right` to the second occurrence
                    of a conjunction in the succedent.
                - `rule my_rule on=(f(x)) formula="f\\(.*search.*\\)"` applies the rule `my_rule` to the term
                    `f(x)` in a formula matching the regular expression.
                """)
    public static class Parameters {
        @Argument
        @Documentation("Name of the rule to be applied.")
        public @MonotonicNonNull String rulename;

        @Option(value = "on")
        @Documentation("Term on which the rule should be applied to (matching the 'find' clause of the rule). "
            +
            "This may contain placeholders.")
        public @Nullable TermWithHoles on;

        @Option(value = "formula")
        @Documentation("Top-level formula in which the term appears. This may contain placeholders.")
        public @Nullable JTerm formula;

        @Option(value = "occ")
        @Documentation("Occurrence number if more than one occurrence matches. The first occurrence is 1. "
            +
            "If ommitted, there must be exactly one occurrence.")
        public @Nullable Integer occ = -1;

        /**
         * Represents a part of a formula (may use Java regular expressions as long as supported by
         * proof script parser). Rule is applied to the sequent formula which matches that string.
         */
        @Documentation("Instead of giving the toplevl formula completely, a regular expression can be "
            +
            "specified to match the toplevel formula.")
        @Option(value = "matches")
        public @Nullable String matches = null;

        @Option(value = "assumes")
        @Documentation("""
                If the rule has an `\\assumes` clause, this can be used to restrict the instantiations
                """)
        public @Nullable SequentWithHoles assumes;

        @OptionalVarargs(as = JTerm.class, prefix = "inst_")
        @Documentation("Instantiations for term schema variables used in the rule.")
        public Map<String, JTerm> instantiations = new HashMap<>();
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
