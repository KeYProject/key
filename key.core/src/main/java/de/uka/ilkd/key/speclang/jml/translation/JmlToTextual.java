/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.translation;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.parser.ParserException;
import de.uka.ilkd.key.speclang.jml.pretranslation.Behavior;
import de.uka.ilkd.key.speclang.jml.pretranslation.JMLModifier;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLClassAxiom;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLClassInv;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLDepends;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLInitially;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLLoopSpec;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLMethodDecl;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLRepresents;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase;
import de.uka.ilkd.key.speclang.njml.JmlFacade;
import de.uka.ilkd.key.speclang.njml.JmlParser;
import de.uka.ilkd.key.speclang.njml.LabeledParserRuleContext;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Location;
import org.key_project.util.parsing.Position;

import com.github.javaparser.JavaToken;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.SimpleName;
import com.github.javaparser.ast.jml.body.JmlBodyClauseKeyword;
import com.github.javaparser.ast.jml.body.JmlClassAccessibleDeclaration;
import com.github.javaparser.ast.jml.body.JmlClassExprDeclaration;
import com.github.javaparser.ast.jml.body.JmlMethodDeclaration;
import com.github.javaparser.ast.jml.body.JmlRepresentsDeclaration;
import com.github.javaparser.ast.jml.clauses.ContractType;
import com.github.javaparser.ast.jml.clauses.JmlClause;
import com.github.javaparser.ast.jml.clauses.JmlClauseKeyword;
import com.github.javaparser.ast.jml.clauses.JmlContract;
import com.github.javaparser.ast.jml.clauses.JmlInfFlowClause;
import com.github.javaparser.ast.jml.clauses.JmlLabeledClause;
import com.github.javaparser.ast.jml.clauses.JmlMultiExprClause;
import com.github.javaparser.ast.jml.clauses.JmlSignalsClause;
import com.github.javaparser.ast.jml.clauses.JmlSignalsOnlyClause;
import com.github.javaparser.ast.jml.clauses.JmlSimpleExprClause;
import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.DECREASES;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.DIVERGES;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.INFORMATION_FLOW;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.MEASURED_BY;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.RETURNS;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.SIGNALS;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.SIGNALS_ONLY;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.ACCESSIBLE;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.ASSIGNABLE;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.ASSIGNABLE_FREE;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.ENSURES;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.ENSURES_FREE;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.REQUIRES;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.REQUIRES_FREE;

/**
 * Converts a JMLtk AST node (a {@link JmlContract} or a class level declaration) into KeY's
 * textual JML representation ({@link TextualJMLConstruct}), which the rest of the KeY
 * translation pipeline consumes.
 * <p>
 * This is necessary because the KeY specific translation consumes parse trees of KeY's own JML
 * grammar ({@code JmlParser.g4}). The individual constructs are therefore re-serialized to text
 * and re-parsed with the respective grammar rule. Due to differences between the JMLtk printer
 * and KeY's grammar, the text is assembled per construct kind rather than taken from
 * {@code Node#toString()} blindly.
 */
public final class JmlToTextual {
    private static final Logger LOGGER = LoggerFactory.getLogger(JmlToTextual.class);

    /**
     * Clause types whose loss is a documented, accepted gap (see JML_MAPPING.md). Any clause
     * type <em>not</em> on this list that fails to translate aborts the load with a loud error
     * instead of being silently skipped, so that a weakened contract is never proven. Starts
     * empty; entries are added only when triaging shows the construct is genuinely unsupported
     * and its loss is acceptable.
     */
    private static final Set<Class<? extends JmlClause>> KNOWN_GAPS = Set.of();

    private static final Map<Modifier.DefaultKeyword, JMLModifier> JML_MODIFIERS;

    static {
        Map<Modifier.DefaultKeyword, JMLModifier> m = new HashMap<>();
        for (JMLModifier jm : JMLModifier.values()) {
            m.put(jm.getParserKeyword(), jm);
        }
        JML_MODIFIERS = m;
    }

    private JmlToTextual() {
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    /**
     * Converts the given contract into textual spec cases. The main contract and all
     * sub-contracts (nested specification blocks) are returned. Loop contracts are marked
     * accordingly.
     *
     * @return one spec case per (sub-)contract
     */
    public static ImmutableList<TextualJMLSpecCase> toSpecCases(JmlContract contract) {
        return toSpecCases(contract, null);
    }

    /**
     * Collects the specification cases of a (possibly nested) contract. JML allows a specification
     * case to be nested: the clauses before a nested block are shared by all nested cases, and the
     * bare outer case is not a specification case of its own (issue #220). The clauses are
     * therefore merged into every nested case, and only the innermost cases are returned.
     *
     * @param contract the contract to translate
     * @param inherited the clauses inherited from the enclosing contract, or {@code null}
     * @return one spec case per innermost contract
     */
    private static ImmutableList<TextualJMLSpecCase> toSpecCases(JmlContract contract,
            @Nullable TextualJMLSpecCase inherited) {
        TextualJMLSpecCase specCase = toSpecCase(contract);
        if (inherited != null) {
            specCase = specCase.merge(inherited);
        }
        if (contract.getSubContracts().isEmpty()) {
            return ImmutableList.of(specCase);
        }
        ImmutableList<TextualJMLSpecCase> result = ImmutableList.of();
        for (JmlContract sub : contract.getSubContracts()) {
            result = result.append(toSpecCases(sub, specCase));
        }
        return result;
    }

    /**
     * Converts a loop invariant contract (jmltk {@link ContractType#LOOP_INV}) into a textual
     * loop specification.
     */
    public static TextualJMLLoopSpec toLoopSpec(JmlContract contract) {
        JmlSideEffectChecker.check(contract);
        TextualJMLLoopSpec loopSpec = new TextualJMLLoopSpec(mapModifiers(contract.getModifiers()));
        for (JmlClause clause : contract.getClauses()) {
            try {
                handleLoopSpecClause(loopSpec, clause);
            } catch (RuntimeException e) {
                if (!KNOWN_GAPS.contains(clause.getClass())) {
                    LOGGER.error("Cannot translate loop specification clause '{}': {}",
                        clause, e.getMessage());
                    throw e;
                }
                LOGGER.warn("Skipping unsupported loop specification clause (known gap, "
                    + "allow-listed): {}", e.getMessage());
            }
        }
        return loopSpec;
    }

    public static TextualJMLClassInv toClassInv(JmlClassExprDeclaration decl) {
        checkKind(decl, JmlBodyClauseKeyword.INVARIANT, JmlBodyClauseKeyword.INVARIANT_FREE);
        JmlSideEffectChecker.check(decl);
        boolean free = decl.getKind().getValue() == JmlBodyClauseKeyword.INVARIANT_FREE;
        var ctx = parse(JmlParser::class_invariant,
            (free ? "invariant_free " : "invariant ") + decl.getInvariant() + ";", decl);
        return new TextualJMLClassInv(mapModifiers(decl.getModifiers()), ctx, free);
    }

    public static TextualJMLInitially toInitially(JmlClassExprDeclaration decl) {
        checkKind(decl, JmlBodyClauseKeyword.INITIALLY);
        JmlSideEffectChecker.check(decl);
        var ctx =
            parse(JmlParser::initially_clause, "initially " + decl.getInvariant() + ";", decl);
        return new TextualJMLInitially(mapModifiers(decl.getModifiers()),
            new LabeledParserRuleContext(ctx));
    }

    public static TextualJMLClassAxiom toClassAxiom(JmlClassExprDeclaration decl) {
        if (decl.getKind().getValue() != JmlBodyClauseKeyword.AXIOM) {
            throw new IllegalArgumentException(
                "Unsupported class level construct kind: " + decl.getKind());
        }
        JmlSideEffectChecker.check(decl);
        var ctx = parse(JmlParser::class_axiom, "axiom " + decl.getInvariant() + ";", decl);
        return new TextualJMLClassAxiom(mapModifiers(decl.getModifiers()),
            new LabeledParserRuleContext(ctx));
    }

    public static TextualJMLRepresents toRepresents(JmlRepresentsDeclaration decl) {
        JmlSideEffectChecker.check(decl);
        var ctx = parse(JmlParser::represents_clause,
            "represents " + decl.getName() + " = " + decl.getExpr() + ";", decl);
        return new TextualJMLRepresents(mapModifiers(decl.getModifiers()),
            new LabeledParserRuleContext(ctx));
    }

    public static TextualJMLDepends toDepends(JmlClassAccessibleDeclaration decl) {
        JmlSideEffectChecker.check(decl);
        StringBuilder text = new StringBuilder("accessible ");
        text.append(decl.getVariable()).append(": ");
        text.append(exprList(decl.getExpressions()));
        if (decl.getMeasuredBy().isPresent()) {
            text.append(" \\measured_by ").append(decl.getMeasuredBy().get());
        }
        text.append(';');
        // a class-level accessible declaration names a measured variable, i.e. it is a depends
        // clause; KeY's grammar only accepts the "variable: store-refs" form there
        var ctx = parse(JmlParser::depends_clause, text.toString(), decl);
        return new TextualJMLDepends(mapModifiers(decl.getModifiers()),
            new Name[] { HeapLDT.BASE_HEAP_NAME }, new LabeledParserRuleContext(ctx));
    }

    /**
     * Re-serializes a model method declaration into KeY's textual form.
     */
    public static TextualJMLMethodDecl toMethodDecl(JmlMethodDeclaration decl) {
        MethodDeclaration m = decl.getMethodDeclaration();
        StringBuilder text = new StringBuilder();
        text.append(m.getType()).append(' ').append(m.getName()).append('(');
        text.append(m.getParameters().stream()
                .map(p -> p.getType() + " " + p.getName()).collect(java.util.stream.Collectors
                        .joining(", ")));
        text.append(')');
        if (m.getBody().isPresent()) {
            text.append(' ').append(m.getBody().get());
        } else {
            text.append(';');
        }
        var ctx = parse(JmlParser::method_declaration, text.toString(), decl);
        return new TextualJMLMethodDecl(mapModifiers(m.getModifiers()), ctx);
    }

    /**
     * Maps JMLtk modifiers onto KeY's {@link JMLModifier}s. JML documentation modifiers (which
     * are handled by JMLtk) are filtered out.
     */
    public static ImmutableList<JMLModifier> mapModifiers(NodeList<Modifier> modifiers) {
        ImmutableList<JMLModifier> result = ImmutableList.nil();
        for (Modifier mod : modifiers) {
            if (!(mod.getKeyword() instanceof Modifier.DefaultKeyword kw)) {
                continue;
            }
            JMLModifier jm = JML_MODIFIERS.get(kw);
            if (jm != null) {
                result = result.append(jm);
            }
        }
        return result;
    }

    /**
     * Maps a JMLtk contract behavior onto KeY's {@link Behavior}.
     */
    public static Behavior mapBehavior(
            com.github.javaparser.ast.jml.clauses.JmlContractBehavior behavior) {
        if (behavior == null || behavior.getValue() == null) {
            return Behavior.NONE;
        }
        return switch (behavior.getValue()) {
            case NONE -> Behavior.NONE;
            case BEHAVIOR -> Behavior.BEHAVIOR;
            case NORMAL -> Behavior.NORMAL_BEHAVIOR;
            case EXCEPTIONAL -> Behavior.EXCEPTIONAL_BEHAVIOR;
            case MODEL -> Behavior.MODEL_BEHAVIOR;
            case BREAK -> Behavior.BREAK_BEHAVIOR;
            case CONTINUE -> Behavior.CONTINUE_BEHAVIOR;
            case RETURN -> Behavior.RETURN_BEHAVIOR;
            // `abrupt` is a generic behavior encompassing break/continue/return
            case ABRUPT -> Behavior.NONE;
        };
    }

    // -------------------------------------------------------------------------
    // contract (spec case) handling
    // -------------------------------------------------------------------------

    private static TextualJMLSpecCase toSpecCase(JmlContract contract) {
        JmlSideEffectChecker.check(contract);
        TextualJMLSpecCase specCase = new TextualJMLSpecCase(mapModifiers(contract.getModifiers()),
            contract.getBehavior().map(JmlToTextual::mapBehavior).orElse(Behavior.NONE));
        contract.getName().ifPresent(n -> specCase.addName(n.getIdentifier()));
        if (contract.getType() == ContractType.LOOP) {
            specCase.setLoopContract(true);
        }
        boolean loop = contract.getType() == ContractType.LOOP;
        for (JmlClause clause : contract.getClauses()) {
            try {
                handleContractClause(specCase, clause, loop);
            } catch (RuntimeException e) {
                if (!KNOWN_GAPS.contains(clause.getClass())) {
                    LOGGER.error("Cannot translate contract clause '{}': {}", clause,
                        e.getMessage());
                    throw e;
                }
                LOGGER.warn(
                    "Skipping unsupported contract clause (known gap, allow-listed): {}",
                    e.getMessage());
            }
        }
        return specCase;
    }

    private static void handleContractClause(TextualJMLSpecCase specCase, JmlClause clause,
            boolean loopContract) {
        if (clause instanceof JmlSimpleExprClause simple) {
            handleSimpleClause(specCase, simple, loopContract);
        } else if (clause instanceof JmlMultiExprClause multi) {
            handleMultiClause(specCase, multi, loopContract);
        } else if (clause instanceof JmlLabeledClause labeled) {
            handleLabeledClause(specCase, labeled);
        } else if (clause instanceof JmlSignalsClause signals) {
            handleSignalsClause(specCase, signals);
        } else if (clause instanceof JmlSignalsOnlyClause signalsOnly) {
            handleSignalsOnlyClause(specCase, signalsOnly);
        } else if (clause instanceof JmlInfFlowClause infFlow) {
            handleInfFlowClause(specCase, infFlow, loopContract);
        } else {
            throw new IllegalArgumentException(
                "Unsupported contract clause: " + clause.getClass().getSimpleName() + " " + clause);
        }
    }

    private static void handleSimpleClause(TextualJMLSpecCase specCase, JmlSimpleExprClause clause,
            boolean loopContract) {
        String expr = clause.getExpression().toString();
        switch (clause.getKind().getValue()) {
            case REQUIRES, REQUIRES_FREE, REQUIRES_REDUNDANTLY -> {
                // The pre-takeover lexer accepted the `_redundantly` suffix as part of the
                // REQUIRES token, so it was translated exactly like a plain requires clause.
                boolean free = clause.getKind().getValue() == JmlClauseKeyword.REQUIRES_FREE;
                List<String> heaps = heaps(clause.getHeaps());
                var ctx = parse(JmlParser::requires_clause,
                    (free ? "requires_free" : "requires") + heapsText(heaps) + " " + expr + ";",
                    clause);
                addHeapClause(specCase, free ? REQUIRES_FREE : REQUIRES, heaps, ctx,
                    free ? OriginTermLabel.SpecType.REQUIRES_FREE
                            : OriginTermLabel.SpecType.REQUIRES);
            }
            case ENSURES, ENSURES_FREE, ENSURES_REDUNDANTLY -> {
                // See the REQUIRES case: `ensures_redundantly` was parsed as a plain ensures
                // clause by the pre-takeover front-end.
                boolean free = clause.getKind().getValue() == JmlClauseKeyword.ENSURES_FREE;
                List<String> heaps = heaps(clause.getHeaps());
                var ctx = parse(JmlParser::ensures_clause,
                    (free ? "ensures_free" : "ensures") + heapsText(heaps) + " " + expr + ";",
                    clause);
                addHeapClause(specCase, free ? ENSURES_FREE : ENSURES, heaps, ctx,
                    free ? OriginTermLabel.SpecType.ENSURES_FREE
                            : OriginTermLabel.SpecType.ENSURES);
            }
            case DECREASES, DECREASING -> {
                var ctx = parse(JmlParser::variant_function, "decreasing " + expr + ";", clause);
                specCase.addClause(DECREASES, LabeledParserRuleContext
                        .createLabeledParserRuleContext(ctx, OriginTermLabel.SpecType.DECREASES,
                            true));
            }
            case RETURNS, RETURNS_REDUNDANTLY -> {
                var ctx = parse(JmlParser::returns_clause, "returns " + expr + ";", clause);
                specCase.addClause(RETURNS, LabeledParserRuleContext
                        .createLabeledParserRuleContext(ctx, OriginTermLabel.SpecType.RETURNS,
                            true));
            }
            case LOOP_INVARIANT, LOOP_INVARIANT_FREE, LOOP_INVARIANT_REDUNDANTLY, MAINTAINING,
                    MAINTAINING_REDUNDANTLY, INVARIANT, INVARIANT_REDUNDANTLY -> {
                // loop invariants are handled by toLoopSpec; within a loop contract they
                // are not expressible in KeY's grammar
                throw new IllegalArgumentException(
                    "Loop invariant clause inside a loop/block/method contract: " + clause);
            }
            default -> throw new IllegalArgumentException(
                "Unsupported clause kind: " + clause.getKind() + " " + clause);
        }
    }

    private static void handleMultiClause(TextualJMLSpecCase specCase, JmlMultiExprClause clause,
            boolean loopContract) {
        String exprs = exprList(clause.getExpressions());
        switch (clause.getKind().getValue()) {
            case ASSIGNABLE, ASSIGNABLE_REDUNDANTLY, MODIFIABLE, MODIFIABLE_REDUNDANTLY, MODIFIES,
                    MODIFIES_REDUNDANTLY -> {
                List<String> heaps = heaps(clause.getHeaps());
                var ctx = parse(JmlParser::assignable_clause,
                    "assignable" + heapsText(heaps) + " " + exprs + ";", clause);
                addHeapClause(specCase, ASSIGNABLE, heaps, ctx,
                    OriginTermLabel.SpecType.ASSIGNABLE);
            }
            case ASSIGNABLE_FREE -> {
                List<String> heaps = heaps(clause.getHeaps());
                var ctx = parse(JmlParser::assignable_clause,
                    "assignable_free" + heapsText(heaps) + " " + exprs + ";", clause);
                addHeapClause(specCase, ASSIGNABLE_FREE, heaps, ctx,
                    OriginTermLabel.SpecType.ASSIGNABLE_FREE);
            }
            case ACCESSIBLE, CALLABLE, CALLABLE_REDUNDANTLY -> {
                List<String> heaps = heaps(clause.getHeaps());
                var name = clause.getName();
                if (name.isPresent()) {
                    // `accessible \inv : \everything;` is JML's depends-clause form, where the
                    // name before the colon is not part of a clause of a specification case.
                    // Reject it with a diagnostic pointing at the offending colon instead of
                    // silently dropping the name.
                    throw new ParserException(
                        "A depends clause is not a clause of a specification case",
                        colonLocation(clause, name.get()));
                }
                var ctx = parse(JmlParser::accessible_clause,
                    "accessible" + heapsText(heaps) + " " + exprs + ";", clause);
                addHeapClause(specCase, ACCESSIBLE, heaps, ctx,
                    OriginTermLabel.SpecType.ACCESSIBLE);
            }
            case MEASURED_BY -> {
                var ctx =
                    parse(JmlParser::measured_by_clause, "measured_by " + exprs + ";", clause);
                specCase.addClause(MEASURED_BY, LabeledParserRuleContext
                        .createLabeledParserRuleContext(ctx, OriginTermLabel.SpecType.MEASURED_BY,
                            true));
            }
            case DIVERGES, DIVERGES_REDUNDANTLY -> {
                var ctx = parse(JmlParser::diverges_clause, "diverges " + exprs + ";", clause);
                specCase.addClause(DIVERGES, new LabeledParserRuleContext(ctx));
            }
            default -> throw new IllegalArgumentException(
                "Unsupported clause kind: " + clause.getKind() + " " + clause);
        }
    }

    /**
     * Computes the location of the colon after the name in a named {@code accessible} clause
     * ({@code accessible \inv : \everything;}). The colon follows the name in the re-serialized
     * text, so its column is derived from the clause start and the name identifier.
     */
    private static Location colonLocation(JmlMultiExprClause clause, SimpleName label) {
        Location start = JmlFacade.positionedString(clause, "").getLocation();
        Position startPos = start.getPosition();
        if (startPos == Position.UNDEFINED) {
            return start;
        }
        int colonColumn = startPos.column() + "accessible".length() + 1
                + label.getIdentifier().length() + 1;
        return new Location(start.getFileUri(),
            Position.newOneBased(startPos.line(), colonColumn));
    }

    private static void handleLabeledClause(TextualJMLSpecCase specCase, JmlLabeledClause clause) {
        String label = clause.getLabel().map(SimpleName::getIdentifier).orElse(" ");
        String expr = clause.getExpr() == null ? "" : " " + clause.getExpr();
        switch (clause.getKind().getValue()) {
            case BREAKS, BREAKS_REDUNDANTLY -> {
                var ctx = parse(JmlParser::breaks_clause,
                    "breaks (" + label.trim() + ")" + expr + ";", clause);
                specCase.addClause(
                    de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.BREAKS,
                    LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                        OriginTermLabel.SpecType.BREAKS, true));
            }
            case CONTINUES, CONTINUES_REDUNDANTLY -> {
                var ctx = parse(JmlParser::continues_clause,
                    "continues (" + label.trim() + ")" + expr + ";", clause);
                specCase.addClause(
                    de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.CONTINUES,
                    LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                        OriginTermLabel.SpecType.CONTINUES, true));
            }
            default -> throw new IllegalArgumentException(
                "Unsupported labeled clause kind: " + clause.getKind());
        }
    }

    private static void handleSignalsClause(TextualJMLSpecCase specCase, JmlSignalsClause clause) {
        var param = clause.getParameter();
        // JMLtk synthesizes the binder name `\exception` when the source omits it
        // (`signals (E) formula;`). KeY's grammar declares the binder optional, so the
        // synthesized name must not be re-printed.
        String head = "\\exception".equals(param.getNameAsString())
                ? param.getType().asString()
                : param.getType() + " " + param.getName();
        var ctx = parse(JmlParser::signals_clause,
            "signals (" + head + ")" +
                (clause.getExpression() == null ? "" : " " + clause.getExpression()) + ";",
            clause);
        specCase.addClause(SIGNALS, LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
            OriginTermLabel.SpecType.SIGNALS, true));
    }

    private static void handleSignalsOnlyClause(TextualJMLSpecCase specCase,
            JmlSignalsOnlyClause clause) {
        String types = clause.getTypes().stream().map(t -> t.asString())
                .collect(java.util.stream.Collectors.joining(", "));
        var ctx = parse(JmlParser::signals_only_clause, "signals_only " + types + ";", clause);
        specCase.addClause(SIGNALS_ONLY, LabeledParserRuleContext
                .createLabeledParserRuleContext(ctx, OriginTermLabel.SpecType.SIGNALS_ONLY, true));
    }

    private static void handleInfFlowClause(TextualJMLSpecCase specCase, JmlInfFlowClause clause,
            boolean loopContract) {
        String text = infFlowText(clause);
        switch (clause.getKind().getValue()) {
            case SEPARATES -> {
                var ctx = parse(JmlParser::separates_clause, text, clause);
                specCase.addClause(INFORMATION_FLOW, new LabeledParserRuleContext(ctx));
            }
            case LOOP_SEPARATES -> {
                var ctx = parse(JmlParser::loop_separates_clause, text, clause);
                specCase.addClause(INFORMATION_FLOW, new LabeledParserRuleContext(ctx));
            }
            case DETERMINES -> {
                var ctx = parse(JmlParser::determines_clause, text, clause);
                specCase.addClause(INFORMATION_FLOW, new LabeledParserRuleContext(ctx));
            }
            case LOOP_DETERMINES -> {
                var ctx = parse(JmlParser::loop_determines_clause, text, clause);
                specCase.addClause(INFORMATION_FLOW, new LabeledParserRuleContext(ctx));
            }
            default -> throw new IllegalArgumentException(
                "Unsupported information flow clause kind: " + clause.getKind());
        }
    }

    /**
     * Serializes a JMLtk information flow clause back to KeY's JML grammar.
     * <p>
     * The clause text is taken verbatim from the JMLtk token stream whenever possible. The typed
     * AST cannot represent every clause faithfully: {@link JmlInfFlowClause} stores a single
     * expression list per section, so repeated {@code \declassifies}/{@code \erases}/
     * {@code \new_objects} sections are lost in the AST (JMLtk assigns each section to the same
     * field). KeY's grammar accepts repeated sections, and the token stream preserves them
     * exactly, so the original text is used instead of re-printing the lossy AST.
     * <p>
     * The fallback below reproduces the clause from the AST for nodes without a token range (for
     * example synthesized clauses). Its getters are shifted relative to their names (see the
     * generated parser production): {@code getBy()} holds the expressions after the clause
     * keyword, {@code getDeclassifies()} the expressions after {@code \by}, {@code getErases()}
     * those after an explicit {@code \declassifies}, {@code getExpressions()} those after an
     * explicit {@code \erases} and {@code getNewObjects()} those after {@code \new_objects}.
     */
    private static String infFlowText(JmlInfFlowClause clause) {
        String tokenText = clauseTokenText(clause);
        if (tokenText != null) {
            return tokenText;
        }
        StringBuilder text = new StringBuilder();
        switch (clause.getKind().getValue()) {
            case DETERMINES -> text.append("determines ").append(infFlowList(clause.getBy()))
                    .append(" \\by ").append(infFlowBy(clause));
            case SEPARATES -> text.append("separates ").append(infFlowList(clause.getBy()));
            case LOOP_DETERMINES -> {
                requireNoDeclassifyErase(clause);
                text.append("loop_determines ").append(infFlowList(clause.getBy()))
                        .append(" \\by \\itself");
            }
            case LOOP_SEPARATES -> {
                requireNoDeclassifyErase(clause);
                text.append("loop_separates ").append(infFlowList(clause.getBy()));
            }
            default -> throw new IllegalArgumentException(
                "Unsupported information flow clause kind: " + clause.getKind());
        }
        text.append(infFlowTail(clause));
        return text.append(';').toString();
    }

    /**
     * Reconstructs the source text of a JML clause from its JMLtk token range (including the
     * terminating semicolon), or {@code null} if the node carries no token range.
     */
    private static @Nullable String clauseTokenText(JmlClause clause) {
        var range = clause.getTokenRange();
        if (range.isEmpty()) {
            return null;
        }
        StringBuilder text = new StringBuilder();
        for (JavaToken token : range.get()) {
            text.append(token.getText());
        }
        String result = text.toString().strip();
        if (result.isEmpty()) {
            return null;
        }
        return result.endsWith(";") ? result : result + ";";
    }

    /**
     * KeY's {@code loop_determines}/{@code loop_separates} grammar permits only a
     * {@code \new_objects} tail; a {@code \declassifies}/{@code \erases} section cannot be
     * represented and must not be silently dropped.
     */
    private static void requireNoDeclassifyErase(JmlInfFlowClause clause) {
        if (!clause.getErases().isEmpty() || !clause.getExpressions().isEmpty()) {
            throw new IllegalArgumentException(
                "KeY's " + clause.getKind()
                    + " cannot express a \\declassifies/\\erases section: " + clause);
        }
    }

    private static String infFlowBy(JmlInfFlowClause clause) {
        // JMLtk's getDeclassifies() holds the expressions after `\by`.
        NodeList<Expression> by = clause.getDeclassifies();
        return by.isEmpty() ? "\\itself" : exprList(by);
    }

    private static String infFlowTail(JmlInfFlowClause clause) {
        StringBuilder text = new StringBuilder();
        if (!clause.getErases().isEmpty()) {
            // JMLtk: expressions after an explicit `\declassifies`
            text.append(" \\declassifies ").append(exprList(clause.getErases()));
        }
        if (!clause.getExpressions().isEmpty()) {
            // JMLtk: expressions after an explicit `\erases`
            text.append(" \\erases ").append(exprList(clause.getExpressions()));
        }
        if (!clause.getNewObjects().isEmpty()) {
            text.append(" \\new_objects ").append(exprList(clause.getNewObjects()));
        }
        return text.toString();
    }

    private static String infFlowList(NodeList<Expression> expressions) {
        return expressions.isEmpty() ? "\\nothing" : exprList(expressions);
    }

    // -------------------------------------------------------------------------
    // loop specification (loop invariant contract) handling
    // -------------------------------------------------------------------------

    private static void handleLoopSpecClause(TextualJMLLoopSpec loopSpec, JmlClause clause) {
        if (clause instanceof JmlSimpleExprClause simple) {
            switch (simple.getKind().getValue()) {
                case LOOP_INVARIANT, LOOP_INVARIANT_REDUNDANTLY, MAINTAINING,
                        MAINTAINING_REDUNDANTLY, INVARIANT, INVARIANT_REDUNDANTLY -> {
                    boolean free = false;
                    List<String> heaps = heaps(simple.getHeaps());
                    var ctx = parse(JmlParser::loop_invariant,
                        "loop_invariant" + heapsText(heaps) + " " + simple.getExpression() + ";",
                        clause);
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INVARIANT, new Name(heap),
                            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                                OriginTermLabel.SpecType.LOOP_INVARIANT, true));
                    }
                }
                case LOOP_INVARIANT_FREE -> {
                    List<String> heaps = heaps(simple.getHeaps());
                    var ctx = parse(JmlParser::loop_invariant,
                        "loop_invariant_free" + heapsText(heaps) + " " + simple.getExpression()
                            + ";",
                        clause);
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INVARIANT_FREE,
                            new Name(heap), LabeledParserRuleContext.createLabeledParserRuleContext(
                                ctx, OriginTermLabel.SpecType.LOOP_INVARIANT_FREE, true));
                    }
                }
                case DECREASES, DECREASING, DECREASES_REDUNDANTLY -> {
                    var ctx = parse(JmlParser::variant_function,
                        "decreasing " + simple.getExpression() + ";", clause);
                    loopSpec.setVariant(LabeledParserRuleContext
                            .createLabeledParserRuleContext(ctx, OriginTermLabel.SpecType.DECREASES,
                                true));
                }
                default -> throw new IllegalArgumentException(
                    "Unsupported loop specification clause kind: " + simple.getKind());
            }
        } else if (clause instanceof JmlMultiExprClause multi) {
            switch (multi.getKind().getValue()) {
                case ASSIGNABLE, ASSIGNABLE_REDUNDANTLY, MODIFIABLE, MODIFIABLE_REDUNDANTLY,
                        MODIFIES, MODIFIES_REDUNDANTLY -> {
                    List<String> heaps = heaps(multi.getHeaps());
                    String exprs = exprList(multi.getExpressions());
                    var ctx = parse(JmlParser::loop_assignable_clause,
                        "loop_assignable" + heapsText(heaps) + " " + exprs + ";", clause);
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.ASSIGNABLE, new Name(heap),
                            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                                OriginTermLabel.SpecType.ASSIGNABLE, true));
                    }
                }
                case ASSIGNABLE_FREE -> {
                    List<String> heaps = heaps(multi.getHeaps());
                    String exprs = exprList(multi.getExpressions());
                    var ctx = parse(JmlParser::loop_assignable_clause,
                        "loop_assignable_free" + heapsText(heaps) + " " + exprs + ";", clause);
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.ASSIGNABLE_FREE,
                            new Name(heap), LabeledParserRuleContext.createLabeledParserRuleContext(
                                ctx, OriginTermLabel.SpecType.ASSIGNABLE_FREE, true));
                    }
                }
                default -> throw new IllegalArgumentException(
                    "Unsupported loop specification clause kind: " + multi.getKind());
            }
        } else if (clause instanceof JmlInfFlowClause infFlow) {
            String text = infFlowText(infFlow);
            switch (infFlow.getKind().getValue()) {
                case DETERMINES -> {
                    var ctx = parse(JmlParser::determines_clause, text, clause);
                    loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                        HeapLDT.BASE_HEAP_NAME, new LabeledParserRuleContext(ctx));
                }
                case LOOP_DETERMINES -> {
                    var ctx = parse(JmlParser::loop_determines_clause, text, clause);
                    loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                        HeapLDT.BASE_HEAP_NAME, new LabeledParserRuleContext(ctx));
                }
                case SEPARATES -> {
                    var ctx = parse(JmlParser::separates_clause, text, clause);
                    loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                        new LabeledParserRuleContext(ctx));
                }
                case LOOP_SEPARATES -> {
                    var ctx = parse(JmlParser::loop_separates_clause, text, clause);
                    loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                        new LabeledParserRuleContext(ctx));
                }
                default -> throw new IllegalArgumentException(
                    "Unsupported loop specification clause kind: " + infFlow.getKind());
            }
        } else {
            throw new IllegalArgumentException("Unsupported loop specification clause: "
                + clause.getClass().getSimpleName() + " " + clause);
        }
    }

    // -------------------------------------------------------------------------
    // helpers
    // -------------------------------------------------------------------------

    private interface RuleParser<R extends ParserRuleContext> {
        R parse(JmlParser parser);
    }

    /**
     * Parses the given text with the given requested rule of KeY's JML parser, preserving the
     * origin (file/line) of the AST node the text was derived from.
     */
    private static <R extends ParserRuleContext> R parse(RuleParser<R> rule, String text,
            Node origin) {
        JmlParser parser = JmlFacade.createParser(JmlFacade.createLexer(
            JmlFacade.positionedString(origin, text)));
        R ctx = rule.parse(parser);
        parser.getErrorReporter().throwException();
        return ctx;
    }

    /**
     * Parses synthetic JML text that has no source node (e.g. generated default clauses).
     */
    private static <R extends ParserRuleContext> R parse(RuleParser<R> rule, String text) {
        JmlParser parser = JmlFacade.createParser(JmlFacade.createLexer(text));
        R ctx = rule.parse(parser);
        parser.getErrorReporter().throwException();
        return ctx;
    }

    private static void checkKind(JmlClassExprDeclaration decl, JmlBodyClauseKeyword... kinds) {
        for (JmlBodyClauseKeyword kind : kinds) {
            if (decl.getKind().getValue() == kind) {
                return;
            }
        }
        throw new IllegalArgumentException(
            "Unsupported class level construct kind: " + decl.getKind());
    }

    private static void addHeapClause(TextualJMLSpecCase specCase, TextualJMLSpecCase.ClauseHd kind,
            List<String> heaps, ParserRuleContext ctx, OriginTermLabel.SpecType specType) {
        for (String heap : heaps) {
            specCase.addClause(kind, new Name(heap),
                LabeledParserRuleContext.createLabeledParserRuleContext(ctx, specType, true));
        }
    }

    /**
     * Returns the heap names of the given (optional) list, fallback to the (single) base heap.
     */
    private static List<String> heaps(Optional<NodeList<SimpleName>> heaps) {
        return heaps.isPresent() ? heaps(heaps.get()) : baseHeaps();
    }

    private static List<String> heaps(NodeList<SimpleName> heaps) {
        if (heaps == null || heaps.isEmpty()) {
            return baseHeaps();
        }
        List<String> result = new ArrayList<>(heaps.size());
        for (SimpleName h : heaps) {
            result.add(h.getIdentifier());
        }
        return result;
    }

    private static List<String> baseHeaps() {
        return List.of(HeapLDT.BASE_HEAP_NAME.toString());
    }

    private static String heapsText(List<String> heaps) {
        StringBuilder sb = new StringBuilder();
        for (String heap : heaps) {
            sb.append('<').append(heap).append('>');
        }
        return sb.toString();
    }

    private static String exprList(List<Expression> expressions) {
        return expressions.stream().map(Expression::toString)
                .collect(java.util.stream.Collectors.joining(", "));
    }
}
