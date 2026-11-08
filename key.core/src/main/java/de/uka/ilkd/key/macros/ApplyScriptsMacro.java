/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.macros;

import java.util.*;
import java.util.ArrayList;
import java.util.stream.Collectors;

import de.uka.ilkd.key.control.AbstractUserInterfaceControl;
import de.uka.ilkd.key.control.UserInterfaceControl;
import de.uka.ilkd.key.java.JavaTools;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.statement.JmlAssert;
import de.uka.ilkd.key.java.ast.statement.MethodFrame;
import de.uka.ilkd.key.logic.DefaultVisitor;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.pp.Notation;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.JmlAssertBuiltInRuleApp;
import de.uka.ilkd.key.scripts.ProofScriptEngine;
import de.uka.ilkd.key.scripts.ScriptCommandAst;
import de.uka.ilkd.key.scripts.ScriptException;
import de.uka.ilkd.key.scripts.TermWithHoles;
import de.uka.ilkd.key.speclang.njml.JmlLexer;
import de.uka.ilkd.key.speclang.njml.JmlParser;
import de.uka.ilkd.key.speclang.njml.JmlParser.ProofArgContext;
import de.uka.ilkd.key.speclang.njml.JmlParser.ProofCmdCaseContext;
import de.uka.ilkd.key.speclang.njml.JmlParser.ProofCmdContext;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.Term;
import org.key_project.logic.op.Modality;
import org.key_project.prover.engine.ProverTaskListener;
import org.key_project.prover.engine.TaskStartedInfo;
import org.key_project.prover.engine.impl.DefaultTaskStartedInfo;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.java.StringUtil;
import org.key_project.util.lookup.Property;
import org.key_project.util.parsing.Location;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * A proof macro that executes JML proof scripts attached to {@code @assert} statements.
 * <p>
 * This macro processes goals that have JML assertions with embedded proof scripts.
 * For each such goal, it extracts the proof script, resolves any pending updates,
 * handles {@code obtain} variables, and executes the script commands using the
 * {@link ProofScriptEngine}. Goals without JML assertions are delegated to a
 * fallback macro if one is provided.
 * </p>
 * <p>
 * The macro supports:
 * </p>
 * <ul>
 * <li>Execution of proof commands specified in JML assertion proofs</li>
 * <li>Resolution of update applications before script execution</li>
 * <li>Handling of {@code obtain} clauses with various forms (such_that, equals, from_goal)</li>
 * <li>Branch management during script execution</li>
 * <li>Settings stack management (push/pop) to preserve prover configuration</li>
 * </ul>
 *
 * @author Mattias Ulbrich
 */

@NullMarked
public class ApplyScriptsMacro extends AbstractProofMacro {
    private static final Logger LOGGER = LoggerFactory.getLogger(ApplyScriptsMacro.class);
    public static final Property<Map<LocationVariable, JFunction>> USER_DATA_JML_OBTAIN_VAR_MAP =
        new Property<>("jml.obtainVarMap");

    private final @Nullable ProofMacro fallBackMacro;

    public ApplyScriptsMacro(@Nullable ProofMacro fallBackMacro) {
        this.fallBackMacro = fallBackMacro;
    }

    @Override
    public String getName() {
        return "Apply scripts macro";
    }

    @Override
    public @Nullable String getCategory() {
        return null;
    }

    @Override
    public String getDescription() {
        return "Apply scripts";
    }

    @Override
    public boolean canApplyTo(Proof proof, ImmutableList<@NonNull Goal> goals,
            @Nullable PosInOccurrence posInOcc) {
        return fallBackMacro != null && fallBackMacro.canApplyTo(proof, goals, posInOcc)
                || goals.exists(g -> getJmlAssert(g.node()) != null);
    }

    /**
     * A wrapper for a {@link JTerm} that contains obtain variables which need to be resolved
     * before the term can be used in proof script execution.
     * <p>
     * Obtain variables are placeholders (represented as {@link LocationVariable}) that are
     * bound to concrete values during script execution via {@code __obtain} commands. This
     * record defers the resolution of these variables until the term is actually needed,
     * ensuring proper sequencing where obtain variables must be bound before use.
     * </p>
     */
    record ObtainAwareTerm(JTerm term) {
        /**
         * Resolves all obtain variables in this term by replacing them with their bound
         * values from the given obtain map.
         *
         * @param obtainMap a mapping from obtain variables ({@link LocationVariable}) to their
         *        bound values ({@link JFunction}); variables not present in this map will
         *        cause an error if they appear in the term
         * @param services the proof services used for term factory operations
         * @return a new {@link JTerm} with all obtain variables replaced by their resolved values
         * @throws RuntimeException if the term contains an obtain variable that has not been
         *         bound yet (i.e., appears in the term before being obtained)
         */
        JTerm resolve(Map<LocationVariable, JFunction> obtainMap, Services services) {
            OpReplacer pvr = new OpReplacer(obtainMap, services.getTermFactory());
            // replace yields null only for a null input (see OpReplacer.replace); this term is a
            // non-null record component and the obtain map holds no whole-term keys.
            JTerm result = Objects.requireNonNull(pvr.replace(term));
            assertNoObtainVarsLeft(result, obtainMap);
            return result;
        }

        private void assertNoObtainVarsLeft(JTerm term,
                Map<LocationVariable, JFunction> obtainMap) {
            var v = new DefaultVisitor() {
                @Override
                public void visit(Term visited) {
                    if (obtainMap.containsKey(term.op())) {
                        throw new RuntimeException(
                            "Use of obtain variable before it being obtained: " + term.op());
                    }
                }
            };
            term.execPreOrder(v);
        }
    }

    private static @Nullable JmlAssert getJmlAssert(@Nullable Node node) {
        if (node == null) {
            return null;
        }
        final Node parent = node.parent();
        if (parent == null) {
            return null;
        }
        RuleApp ruleApp = parent.getAppliedRuleApp();
        if (ruleApp instanceof JmlAssertBuiltInRuleApp) {
            PosInOccurrence pos = ruleApp.posInOccurrence();
            if (pos == null) {
                return null;
            }
            JTerm target = (JTerm) pos.subTerm();
            if (target.op() instanceof UpdateApplication) {
                target = UpdateApplication.getTarget(target);
            }
            final SourceElement activeStatement = JavaTools.getActiveStatement(target.javaBlock());
            if (activeStatement instanceof JmlAssert jmlAssert
                    && jmlAssert.getAssertionProof() != null) {
                return jmlAssert;
            }
        }
        return null;
    }

    /**
     * The applied rule at the goal is a script-created update application whose position is
     * always present; the dereferences of the (nullable) parent node, rule application and
     * position are suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    private static @Nullable OpReplacer getUpdateReplacer(Goal goal) {
        RuleApp ruleApp = goal.node().parent().getAppliedRuleApp();
        Term appliedOn = ruleApp.posInOccurrence().subTerm();
        if (appliedOn.op() instanceof UpdateApplication) {
            var update = UpdateApplication.getUpdate((JTerm) appliedOn);
            Map<JTerm, JTerm> updates = new LinkedHashMap<>();
            Services services = goal.proof().getServices();
            collectUpdates(update, updates, services);
            return new OpReplacer(updates, services.getTermFactory());
        }
        return null;
    }

    private static void collectUpdates(JTerm update, Map<JTerm, JTerm> updates, Services services) {
        switch (update.op()) {
            case ElementaryUpdate eu ->
                updates.put(services.getTermBuilder().var((ProgramVariable) eu.lhs()),
                    update.sub(0));

            case UpdateJunctor uj -> {
                collectUpdates(update.sub(0), updates, services);
                collectUpdates(update.sub(1), updates, services);
            }

            default ->
                throw new IllegalStateException(
                    "Unexpected update operation: " + update.op().getClass());
        }
    }

    /**
     * The applied rule at the goal is a script-created update application whose position is
     * always present; the dereferences of the (nullable) parent node, rule application and
     * position are suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    private static JavaBlock getJavaBlock(Goal goal) {
        RuleApp ruleApp = goal.node().parent().getAppliedRuleApp();
        JTerm appliedOn = (JTerm) ruleApp.posInOccurrence().subTerm();
        if (appliedOn.op() instanceof UpdateApplication) {
            appliedOn = UpdateApplication.getTarget(appliedOn);
        }
        assert appliedOn.op() instanceof Modality;
        return appliedOn.javaBlock();
    }

    /**
     * The script-macro infrastructure guarantees that a prover task listener is attached while
     * the macro is executed; the dereferences of the (nullable) listener are suppressed with a
     * scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    public ProofMacroFinishedInfo applyTo(UserInterfaceControl uic, Proof proof,
            ImmutableList<Goal> goals, @Nullable PosInOccurrence posInOcc,
            @Nullable ProverTaskListener listener)
            throws Exception {
        ArrayList<Goal> laterGoals = new ArrayList<>(goals.size());
        for (Goal goal : goals) {
            if (Thread.interrupted()) {
                throw new InterruptedException();
            }

            JmlAssert jmlAssert = getJmlAssert(goal.node());
            if (jmlAssert == null) {
                laterGoals.add(goal);
                continue;
            }

            listener.taskStarted(new DefaultTaskStartedInfo(TaskStartedInfo.TaskKind.Other,
                "Running attached script from goal " + goal.node().serialNr(), 0));

            // getJmlAssert only returns a non-null assertion after checking that the assertion
            // proof exists (see getJmlAssert), so the proof script is always present here.
            KeyAst.JMLProofScript proofScript =
                Objects.requireNonNull(jmlAssert.getAssertionProof());
            Map<ParserRuleContext, JTerm> termMap =
                getTermMap(jmlAssert, getJavaBlock(goal), proof.getServices());
            // We heavily rely on that variables have been computed before, otherwise this will
            // raise an NPE.
            // The obtain map deliberately stores null for obtain variables until an __obtain
            // command binds them (see makeObtainVarMap), and no JmlIO is available while a macro
            // runs, so collectVariablesInProof(null) is the intended invocation; null JFunction
            // values are unbound-obtain sentinels that OpReplacer leaves untouched.
            @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible",
                "nullness:argument.type.incompatible" })
            Map<LocationVariable, JFunction> obtainMap =
                makeObtainVarMap(jmlAssert.collectVariablesInProof(null));
            OpReplacer updateReplacer = getUpdateReplacer(goal);
            List<ScriptCommandAst> renderedProof =
                renderProof(proofScript, termMap, updateReplacer, proof.getServices());
            ProofScriptEngine pse = new ProofScriptEngine(proof);
            pse.setInitiallySelectedGoal(goal);
            pse.getStateMap().getUserData().set(USER_DATA_JML_OBTAIN_VAR_MAP, obtainMap);
            pse.getStateMap().getValueInjector().addConverter(Integer.class, ObtainAwareTerm.class,
                oat -> {
                    String numberStr = Notation.NumLiteral.printNumberTerm(oat.term);
                    if (numberStr == null)
                        throw new ScriptException(
                            "Expected a number literal, but got: " + oat.term);
                    return Integer.parseInt(numberStr);
                });
            pse.getStateMap().getValueInjector().addConverter(JTerm.class, ObtainAwareTerm.class,
                oat -> oat.resolve(obtainMap, goal.proof().getServices()));
            // TODO: Perhaps have holes also in JML?
            pse.getStateMap().getValueInjector().addConverter(TermWithHoles.class,
                ObtainAwareTerm.class,
                oat -> new TermWithHoles(oat.resolve(obtainMap, goal.proof().getServices())));
            pse.getStateMap().getValueInjector().addConverter(boolean.class, ObtainAwareTerm.class,
                oat -> Boolean.parseBoolean(oat.term.toString()));
            pse.getStateMap().getValueInjector().addConverter(String.class, ObtainAwareTerm.class,
                oat -> oat.term.toString());
            LOGGER.debug("---- Script");
            LOGGER.debug(renderedProof.stream()
                    .map(ScriptCommandAst::asCommandLine)
                    .collect(Collectors.joining("\n")));
            LOGGER.debug("---- End Script");

            pse.execute((AbstractUserInterfaceControl) uic, renderedProof);
        }
        listener.taskStarted(new DefaultTaskStartedInfo(TaskStartedInfo.TaskKind.Other,
            "Running fallback macro on the remaining goals", 0));

        if (Thread.interrupted()) {
            throw new InterruptedException();
        }

        if (fallBackMacro != null && !laterGoals.isEmpty()) {
            fallBackMacro.applyTo(uic, proof, ImmutableList.fromList(laterGoals), posInOcc,
                listener);
        }

        return new ProofMacroFinishedInfo(this, proof);
    }


    private Map<ParserRuleContext, JTerm> getTermMap(JmlAssert jmlAssert, JavaBlock javaBlock,
            Services services) {
        SpecificationRepository.@Nullable JmlStatementSpec jmlspec =
            services.getSpecificationRepository().getStatementSpec(jmlAssert);
        if (jmlspec == null) {
            throw new IllegalStateException(
                "No specification found for JML assert statement at " + jmlAssert);
        }
        ImmutableList<JTerm> terms = ImmutableList.of();
        for (int i = jmlspec.terms().size() - 1; i >= 1; i--) {
            terms = terms.prepend(correctSelfVar(i, javaBlock, jmlspec, services));
        }
        ImmutableList<JmlParser.ExpressionContext> jmlExprs = jmlAssert.collectTerms().tail();
        Map<ParserRuleContext, JTerm> result = new IdentityHashMap<>();
        assert terms.size() == jmlExprs.size();
        for (int i = 0; i < terms.size(); i++) {
            result.put(jmlExprs.get(i), terms.get(i));
        }
        return result;
    }

    /**
     * For some reason, the self variable in the spec is not the same as the self variable and needs
     * to
     * be corrected.
     */
    private JTerm correctSelfVar(int index, JavaBlock javaBlock,
            SpecificationRepository.JmlStatementSpec spec, Services services) {
        final MethodFrame frame = JavaTools.getInnermostMethodFrame(javaBlock, services);
        // The java block of a method-body goal always has an innermost method frame; getSelfTerm
        // dereferences the frame, so a null frame would have raised an NPE here regardless.
        final JTerm self = MiscTools.getSelfTerm(Objects.requireNonNull(frame), services);
        return spec.getTerm(services, self, index);

    }

    private Map<LocationVariable, @Nullable JFunction> makeObtainVarMap(
            ImmutableList<LocationVariable> locationVariables) {
        HashMap<LocationVariable, @Nullable JFunction> result = new LinkedHashMap<>();
        for (LocationVariable lv : locationVariables) {
            result.put(lv, null);
        }
        return result;
    }

    private static List<ScriptCommandAst> renderProof(KeyAst.JMLProofScript script,
            Map<ParserRuleContext, JTerm> termMap, @Nullable OpReplacer update, Services services)
            throws ScriptException {
        List<ScriptCommandAst> result = new ArrayList<>();
        // Push current settings onto the settings stack
        result.add(new ScriptCommandAst("set", Map.of("stack", "push"), List.of()));
        // Prepare by resolving the update
        result.add(new ScriptCommandAst("oss", Map.of("recentOnly", true), List.of()));
        for (ProofCmdContext proofCmdContext : script.ctx.proofCmd()) {
            result.addAll(renderProofCmd(proofCmdContext, termMap, update, services));
        }
        // Pop settings stack to restore old settings
        result.add(new ScriptCommandAst("set", Map.of("stack", "pop"), List.of()));
        return result;
    }

    private static List<ScriptCommandAst> renderProofCmd(ProofCmdContext ctx,
            Map<ParserRuleContext, JTerm> termMap,
            @Nullable OpReplacer update, Services services) throws ScriptException {
        List<ScriptCommandAst> result = new ArrayList<>();

        // Push the current branch context
        result.add(new ScriptCommandAst("branches", Map.of(), List.of("push")));

        // Compose the command itself
        if (ctx.obtain != null) {
            ScriptCommandAst command = renderObtainCommand(ctx, termMap, update, services);
            result.add(command);
        } else {
            ScriptCommandAst command = renderRegularCommand(ctx, termMap, update, services);
            result.add(command);
        }

        // handle followup proofCmd if present
        JmlParser.ProofCmdSuffixContext suffix = ctx.proofCmdSuffix();
        if (suffix != null) {
            if (!suffix.proofCmd().isEmpty()) {
                result.add(new ScriptCommandAst("branches", Map.of(), List.of("single")));
                for (ProofCmdContext proofCmdContext : suffix.proofCmd()) {
                    result.addAll(renderProofCmd(proofCmdContext, termMap, update, services));
                }
            }

            // handle proofCmdCases if present
            for (ProofCmdCaseContext pcase : suffix.proofCmdCase()) {
                String label = StringUtil.stripQuotes(pcase.label.getText());
                result.add(new ScriptCommandAst("branches", Map.of("branch", label),
                    List.of("select")));
                for (ProofCmdContext proofCmdContext : pcase.proofCmd()) {
                    result.addAll(renderProofCmd(proofCmdContext, termMap, update, services));
                }
            }
        }

        // Pop the branch stack
        result.add(new ScriptCommandAst("branches", Map.of(), List.of("pop")));

        return result;
    }

    private static ScriptCommandAst renderObtainCommand(ProofCmdContext ctx,
            Map<ParserRuleContext, JTerm> termMap,
            @Nullable OpReplacer update, Services services) throws ScriptException {
        Map<String, Object> named = new HashMap<>();

        String argName = switch (ctx.obtKind.getType()) {
            case JmlLexer.SUCH_THAT -> "such_that";
            case JmlLexer.EQUAL_SINGLE -> "equals";
            case JmlLexer.FROM_GOAL -> "from_goal";
            default -> throw new ScriptException("Unknown obtain kind: " + ctx.obtKind.getText());
        };

        named.put("var", ctx.var.getText());

        if (ctx.expression() == null) {
            named.put(argName, true);
        } else {
            JmlParser.ExpressionContext exp = ctx.expression();
            Object value;
            if (isStringLiteral(exp)) {
                value = StringUtil.stripQuotes(exp.getText());
            } else {
                value = termMap.get(exp);
                if (update != null) {
                    // Wrap in update application if an update is present
                    value = update.replace((JTerm) value);
                }
            }
            // ScriptCommandAst rejects null argument values (see its javadoc); a missing map
            // entry is the only source of null here and would break script execution anyway.
            named.put(argName, Objects.requireNonNull(value));
        }

        return new ScriptCommandAst("__obtain", named, List.of(), Location.fromToken(ctx.start));
    }

    private static @NonNull ScriptCommandAst renderRegularCommand(ProofCmdContext ctx,
            Map<ParserRuleContext, JTerm> termMap, @Nullable OpReplacer update, Services services) {
        Map<String, Object> named = new HashMap<>();
        List<Object> positional = new ArrayList<>();
        for (ProofArgContext argContext : ctx.proofArg()) {
            Object value;
            JmlParser.ExpressionContext exp = argContext.expression();
            if (isStringLiteral(exp)) {
                value = StringUtil.stripQuotes(exp.getText());
            } else {
                value = termMap.get(exp);
                if (update != null) {
                    // Wrap in update application if an update is present
                    value = update.replace((JTerm) value);
                }
            }
            // ScriptCommandAst rejects null argument values (see its javadoc); a missing map
            // entry is the only source of null here and would break script execution anyway.
            value = Objects.requireNonNull(value);
            if (value instanceof JTerm term) {
                value = new ObtainAwareTerm(term);
            }
            if (argContext.argLabel != null) {
                named.put(argContext.argLabel.getText(), value);
            } else {
                positional.add(value);
            }
        }
        return new ScriptCommandAst(ctx.cmd.getText(), named, positional,
            Location.fromToken(ctx.start));
    }


    private static boolean isStringLiteral(JmlParser.ExpressionContext ctx) {
        return ctx.start == ctx.stop && ctx.start.getType() == JmlParser.STRING_LITERAL;
    }
}
