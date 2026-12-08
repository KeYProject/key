/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.macros;

import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import de.uka.ilkd.key.control.AbstractUserInterfaceControl;
import de.uka.ilkd.key.control.UserInterfaceControl;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramMethod;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.scripts.ProofScriptEngine;
import de.uka.ilkd.key.scripts.ScriptCommandAst;
import de.uka.ilkd.key.speclang.jml.translation.Context;
import de.uka.ilkd.key.speclang.jml.translation.JMLSpecFactory;
import de.uka.ilkd.key.speclang.njml.JmlIO;
import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.prover.engine.ProverTaskListener;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Executes the {@code \by} proof script of a JML {@code \lemma} declaration on the lemma's proof
 * obligation. A lemma is verified as a boolean model method whose contract is the lemma; the
 * script stored on the method (re-parsed from JMLtk into KeY's proof-script grammar) is run once
 * on the root goal. The macro is chained into {@link ApplyScriptsMacro}, so lemma scripts run
 * together with the assertion scripts the same way.
 */
public class LemmaScriptMacro extends AbstractProofMacro {

    private static final Logger LOGGER = LoggerFactory.getLogger(LemmaScriptMacro.class);

    private static final String ID = "[A-Za-z_$0-9.]+";
    private static final Pattern NAME_PATTERN = Pattern.compile(
        ID + "\\[(" + ID + "::" + ID
            + ")\\(.*\\)\\]\\.JML model_behavior operation contract\\.\\d+");

    @Override
    public String getName() {
        return "lemma-script-auto-macro";
    }

    @Override
    public String getCategory() {
        return null;
    }

    @Override
    public String getDescription() {
        return "Apply the proof scripts of JML lemma declarations";
    }

    @Override
    public boolean canApplyTo(Proof proof, ImmutableList<Goal> goals, PosInOccurrence posInOcc) {
        if (goals.isEmpty() || !goals.stream().allMatch(goal -> goal.node() == proof.root())) {
            // the script is run on the lemma's root goal; afterwards the macro is not applicable
            return false;
        }
        return extractLemmaMethod(proof) != null;
    }

    @Override
    public ProofMacroFinishedInfo applyTo(UserInterfaceControl uic, Proof proof,
            ImmutableList<Goal> goals, PosInOccurrence posInOcc, ProverTaskListener listener)
            throws Exception {
        ProgramMethod pm = extractLemmaMethod(proof);
        if (pm == null) {
            return new ProofMacroFinishedInfo(this, proof);
        }
        KeyAst.JMLProofScript script = lemmaScript(proof.getServices(), pm);
        if (script == null) {
            return new ProofMacroFinishedInfo(this, proof);
        }

        Goal goal = goals.head();
        listener.taskStarted(new org.key_project.prover.engine.impl.DefaultTaskStartedInfo(
            org.key_project.prover.engine.TaskStartedInfo.TaskKind.Other,
            "Running the proof script of lemma " + pm.getName(), 0));

        Services services = proof.getServices();
        JmlIO io = lemmaIo(services, pm);
        Map<ParserRuleContext, JTerm> termMap = new IdentityHashMap<>();
        for (JmlParser.ExpressionContext expression : script.collectTerms()) {
            termMap.put(expression, io.translateTerm(expression));
        }
        Map<LocationVariable, JFunction> obtainMap =
            ApplyScriptsMacro.makeObtainVarMap(script.getObtainedProgramVars(io));
        List<ScriptCommandAst> rendered =
            ApplyScriptsMacro.renderProof(script, termMap, null, services, false);
        LOGGER.debug("---- Lemma script");
        LOGGER.debug(rendered.stream().map(ScriptCommandAst::asCommandLine)
                .reduce("", (a, b) -> a + "\n" + b));
        LOGGER.debug("---- End lemma script");
        ProofScriptEngine engine = ApplyScriptsMacro.prepareEngine(proof, goal, obtainMap);
        // a lemma script may close the proof; the branch bookkeeping must tolerate that
        engine.getStateMap().setFailOnClosedOn(false);
        engine.execute((AbstractUserInterfaceControl) uic, rendered);
        return new ProofMacroFinishedInfo(this, proof);
    }

    private static KeyAst.@Nullable JMLProofScript lemmaScript(Services services,
            ProgramMethod pm) {
        var jmlMethod = services.getJavaService().getMapping()
                .nodeFromKeY(pm.getMethodDeclaration());
        if (jmlMethod == null) {
            return null;
        }
        return jmlMethod.getData(
            de.uka.ilkd.key.java.transformations.MarkerStatementHelper.KEY_LEMMA_SCRIPT);
    }

    private static JmlIO lemmaIo(Services services, ProgramMethod pm) {
        var tb = services.getTermBuilder();
        var pv = new JMLSpecFactory(services).createProgramVariables(pm);
        return new JmlIO(services)
                .context(Context.inMethod(pm, tb))
                .selfVar(pv.selfVar)
                .parameters(pv.paramVars)
                .resultVariable(pv.resultVar)
                .exceptionVariable(pv.excVar)
                .atPres(pv.atPres);
    }

    /**
     * Returns the lemma method the given proof is the contract proof of, or {@code null} for any
     * other proof.
     */
    static @Nullable ProgramMethod extractLemmaMethod(Proof proof) {
        Matcher matcher = NAME_PATTERN.matcher(proof.name().toString());
        if (!matcher.matches()) {
            return null;
        }
        var function = proof.getServices().getNamespaces().functions()
                .lookup(new org.key_project.logic.Name(matcher.group(1)));
        if (function instanceof ProgramMethod pm && pm.isLemma()) {
            return pm;
        }
        return null;
    }
}
