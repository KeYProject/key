/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.RuleAppIndex;
import de.uka.ilkd.key.rule.PosTacletApp;
import de.uka.ilkd.key.rule.RewriteTaclet;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.executor.javadl.RewriteTacletExecutor;
import de.uka.ilkd.key.scripts.meta.Documentation;
import de.uka.ilkd.key.scripts.meta.Option;

import org.key_project.logic.IntIterator;
import org.key_project.logic.PosInTerm;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static org.key_project.prover.indexing.RuleAppIndexMode.INTERACTIVE;

/**
 * This class provides the command <code>rewrite</code>.
 * <p>
 * This command takes two parameters. A term to find, and a term as the substitutent. Parameter
 * class is {@link RewriteCommand.Parameters}.
 * <p>
 *
 * <p>
 * Usage:
 *
 * <pre>
 *     rewrite find="x+y" replace="y+x"; //(mulbrich script syntax)
 *     rewrite find=`y+x` replace=`y+x`; //(psdbg)
 * </pre>
 * </p>
 *
 * @author lulong, grebing, weigl
 */
@Documentation(category = "Fundamental",
    value = """
            The `rewrite` command replaces occurrences of one term with another using rewrite taclets.
            It searches for applicable rewrite rules that transform the `find` term into the `replace` term.

            If some occurrences cannot be rewritten directly, the command applies a cut to establish
            the replacement formula, ensuring the proof can continue.

            #### Examples
            - `rewrite find="x+y" replace="y+x";` //(mulbrich script syntax)
            - `rewrite find=`y+x` replace=`y+x`;` //(psdbg)
            """)
public class RewriteCommand extends AbstractCommand {

    /**
     * List of PosInOcc that haven't been successfully replaced
     */
    private final List<PosInOccurrence> failposInOccs =
        new ArrayList<>();

    /**
     * List of PosInOcc that successfully replaced
     */
    private final List<PosInOccurrence> succposInOccs =
        new ArrayList<>();

    /**
     * Constructs this rewrite command.
     */
    public RewriteCommand() {
        super(Parameters.class);
    }

    @Override
    public String getName() {
        return "rewrite";
    }

    @Override
    public void execute(ScriptCommandAst arguments)
            throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), arguments);

        Proof proof = state().getProof();
        assert proof != null;

        ImmutableList<TacletApp> allApps = findAllTacletApps(args, state());

        // filter all taclets for being applicable on the find term
        List<PosInOccurrence> failposInOccs =
            findAndExecReplacement(args, allApps, state());

        // if not all find terms successfully replaced, apply cut
        if (!failposInOccs.isEmpty()) {

            CutCommand.Parameters param = new CutCommand.Parameters();
            param.formula =
                Objects.requireNonNull(args.replace, "No replacement term was given");
            CutCommand.execute(state(), param);
        }

    }

    /**
     * get all TacletApps that are applicable on the formula term
     */
    private ImmutableList<TacletApp> findAllTacletApps(Parameters p, EngineState state)
            throws ScriptException {
        Services services = state.getProof().getServices();
        TacletFilter filter = TacletFilter.TRUE;
        Goal g = state.getFirstOpenAutomaticGoal();
        RuleAppIndex index = g.ruleAppIndex();

        ImmutableList<TacletApp> allApps = ImmutableList.nil();

        final JTerm pFormula = p.formula;
        // filter taclets that are applicable on the given formula
        // filter taclets that are applicable on the given formula in the antecedent
        for (SequentFormula sf : g.node().sequent().antecedent()) {

            if (pFormula != null) {
                JTerm term = (JTerm) sf.formula();
                if (!RENAMING_TERM_PROPERTY.equalsModThisProperty(term, pFormula)) {
                    continue;
                }
            }
            allApps = allApps.append(index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), true), services, INTERACTIVE));
        }

        // filter taclets that are applicable on the given formula in the succedent
        for (SequentFormula sf : g.node().sequent().succedent()) {
            if (pFormula != null) {
                JTerm term = (JTerm) sf.formula();
                if (!RENAMING_TERM_PROPERTY.equalsModThisProperty(term, pFormula)) {
                    continue;
                }
            }
            allApps = allApps.append(index.getTacletAppAtAndBelow(filter,
                new PosInOccurrence(sf, PosInTerm.getTopLevel(), false), services, INTERACTIVE));
        }

        return allApps;
    }

    /**
     * Filter tacletapps: term = find && result = replace and execute taclet that matches the
     * conditions
     **/
    private List<PosInOccurrence> findAndExecReplacement(Parameters p,
            ImmutableList<TacletApp> list, EngineState state) {

        // Find taclet that transforms find term to replace term, when applied on find term
        for (TacletApp tacletApp : list) {
            if (tacletApp instanceof PosTacletApp pta) {
                if (pta.taclet() instanceof RewriteTaclet rw) {
                    if (pta.taclet().displayName().equals("cut_direct")) {
                        continue;
                    }
                    if (pta.posInOccurrence().subTerm().equals(p.find) && pta.complete()) {
                        // if Term already succ replaced, then skip
                        if (succposInOccs.contains(pta.posInOccurrence())) {
                            continue;
                        }

                        try { // Term not already successfully replaced
                            Goal goalold = state.getFirstOpenAutomaticGoal();
                            if (pta.complete()) {
                                // A null term label state is deliberate here: the script command
                                // requests no label refactoring. The downstream visitor chain
                                // tolerates a null state, only the executor signature is non-null.
                                @SuppressWarnings({ "NullAway", "return.type.incompatible",
                                    "argument.type.incompatible" })
                                SequentFormula rewriteResult =
                                    ((RewriteTacletExecutor) rw.getExecutor()).getRewriteResult(
                                        goalold, null, goalold.proof().getServices(), pta);

                                executeRewriteTaclet(p, pta, goalold, rewriteResult);
                                break;
                            }
                        } catch (Exception e) {
                            if (!failposInOccs.contains(pta.posInOccurrence())) {
                                failposInOccs.add(pta.posInOccurrence());
                            }
                        }
                    }
                }
            }
        }
        return failposInOccs;
    }

    /**
     * Execute taclet pta if after application p.find term is replaced by p.replace throws
     * IllegalArgumentException on not successfully applicable pta
     *
     * @param p
     * @param pta
     * @param goalold
     * @param rewriteResult
     */
    private void executeRewriteTaclet(Parameters p, PosTacletApp pta, Goal goalold,
            SequentFormula rewriteResult) {
        if (rewriteResult.formula().equals(p.replace)
                || getTermAtPos(rewriteResult, pta.posInOccurrence()).equals(p.replace)) {
            failposInOccs.remove(pta.posInOccurrence());
            succposInOccs.add(pta.posInOccurrence());
            goalold.apply(pta);
        } else {
            throw new IllegalArgumentException(
                "Unsuccessful application of rewrite taclet " + pta.taclet().displayName());
        }
    }


    /**
     * Calculates term at the PosInOccurrence pio
     *
     * @param sf top-level formula
     * @param pio PosInOccurrence of the to be returned term
     * @return term at pio
     */
    public JTerm getTermAtPos(SequentFormula sf, PosInOccurrence pio) {
        if (pio.isTopLevel()) {
            return (JTerm) sf.formula();

        } else {
            PosInTerm pit = pio.posInTerm();
            return getSubTerm((JTerm) sf.formula(), pit.iterator());
        }

    }

    /**
     * Gets subterm of t at the postion of pit
     *
     * @param t
     * @param pit
     * @return subterm
     */
    private JTerm getSubTerm(JTerm t, IntIterator pit) {
        if (pit.hasNext()) {
            int i = pit.next();
            return getSubTerm(t.sub(i), pit);
        } else {
            return t;
        }
    }

    public static class Parameters {
        @Option(value = "find")
        @Documentation("The term pattern to search for and replace")
        public @MonotonicNonNull JTerm find;

        @Option(value = "replace")
        @Documentation("The replacement term to substitute for the found term")
        public @MonotonicNonNull JTerm replace;

        @Option(value = "formula")
        @Documentation("Optional top-level formula to restrict the search scope")
        public @Nullable JTerm formula;
    }
}
