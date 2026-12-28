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
import de.uka.ilkd.key.speclang.njml.JmlAst;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Location;
import org.key_project.util.parsing.Position;

import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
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
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.BREAKS;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.CONTINUES;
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
 * Adapts JMLtk AST nodes to KeY's specification-building layer. The adapter only wraps the typed
 * JMLtk nodes into {@link JmlAst} values; no re-serialization or re-parsing happens here.
 */
public final class JmlAstAdapter {
    private static final Logger LOGGER = LoggerFactory.getLogger(JmlAstAdapter.class);

    private static final Set<Class<? extends JmlClause>> KNOWN_GAPS = Set.of();

    private static final Map<Modifier.DefaultKeyword, JMLModifier> JML_MODIFIERS;

    static {
        Map<Modifier.DefaultKeyword, JMLModifier> m = new HashMap<>();
        for (JMLModifier jm : JMLModifier.values()) {
            m.put(jm.getParserKeyword(), jm);
        }
        JML_MODIFIERS = m;
    }

    private JmlAstAdapter() {
    }

    public static ImmutableList<TextualJMLSpecCase> toSpecCases(JmlContract contract) {
        return toSpecCases(contract, null);
    }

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
        return new TextualJMLClassInv(mapModifiers(decl.getModifiers()),
            new JmlAst(decl.getInvariant()),
            decl.getName().map(SimpleName::getIdentifier).orElse(null),
            free);
    }

    public static TextualJMLInitially toInitially(JmlClassExprDeclaration decl) {
        checkKind(decl, JmlBodyClauseKeyword.INITIALLY);
        JmlSideEffectChecker.check(decl);
        return new TextualJMLInitially(mapModifiers(decl.getModifiers()),
            new JmlAst(decl.getInvariant()));
    }

    public static TextualJMLClassAxiom toClassAxiom(JmlClassExprDeclaration decl) {
        if (decl.getKind().getValue() != JmlBodyClauseKeyword.AXIOM) {
            throw new IllegalArgumentException(
                "Unsupported class level construct kind: " + decl.getKind());
        }
        JmlSideEffectChecker.check(decl);
        return new TextualJMLClassAxiom(mapModifiers(decl.getModifiers()),
            new JmlAst(decl.getInvariant()),
            decl.getName().map(SimpleName::getIdentifier).orElse(null));
    }

    public static TextualJMLRepresents toRepresents(JmlRepresentsDeclaration decl) {
        JmlSideEffectChecker.check(decl);
        return new TextualJMLRepresents(mapModifiers(decl.getModifiers()), new JmlAst(decl));
    }

    public static TextualJMLDepends toDepends(JmlClassAccessibleDeclaration decl) {
        JmlSideEffectChecker.check(decl);
        return new TextualJMLDepends(mapModifiers(decl.getModifiers()),
            new Name[] { HeapLDT.BASE_HEAP_NAME }, new JmlAst(decl));
    }

    public static TextualJMLMethodDecl toMethodDecl(JmlMethodDeclaration decl) {
        return toMethodDecl(decl.getMethodDeclaration());
    }

    public static TextualJMLMethodDecl toMethodDecl(
            com.github.javaparser.ast.body.MethodDeclaration decl) {
        return new TextualJMLMethodDecl(mapModifiers(decl.getModifiers()), new JmlAst(decl));
    }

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
            case ABRUPT -> Behavior.NONE;
        };
    }

    private static TextualJMLSpecCase toSpecCase(JmlContract contract) {
        JmlSideEffectChecker.check(contract);
        TextualJMLSpecCase specCase = new TextualJMLSpecCase(mapModifiers(contract.getModifiers()),
            contract.getBehavior().map(JmlAstAdapter::mapBehavior).orElse(Behavior.NONE));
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
        switch (clause.getKind().getValue()) {
            case REQUIRES, REQUIRES_FREE, REQUIRES_REDUNDANTLY -> {
                boolean free = clause.getKind().getValue() == JmlClauseKeyword.REQUIRES_FREE;
                List<String> heaps = heaps(clause.getHeaps());
                addHeapClause(specCase, free ? REQUIRES_FREE : REQUIRES, heaps,
                    new JmlAst(clause.getExpression()),
                    free ? OriginTermLabel.SpecType.REQUIRES_FREE
                            : OriginTermLabel.SpecType.REQUIRES);
            }
            case ENSURES, ENSURES_FREE, ENSURES_REDUNDANTLY -> {
                boolean free = clause.getKind().getValue() == JmlClauseKeyword.ENSURES_FREE;
                List<String> heaps = heaps(clause.getHeaps());
                addHeapClause(specCase, free ? ENSURES_FREE : ENSURES, heaps,
                    new JmlAst(clause.getExpression()),
                    free ? OriginTermLabel.SpecType.ENSURES_FREE
                            : OriginTermLabel.SpecType.ENSURES);
            }
            case DECREASES, DECREASING -> {
                specCase.addClause(DECREASES, JmlAst.createLabeled(clause.getExpression(),
                    OriginTermLabel.SpecType.DECREASES, true));
            }
            case RETURNS, RETURNS_REDUNDANTLY -> {
                specCase.addClause(RETURNS, JmlAst.createLabeled(clause.getExpression(),
                    OriginTermLabel.SpecType.RETURNS, true));
            }
            case LOOP_INVARIANT, LOOP_INVARIANT_FREE, LOOP_INVARIANT_REDUNDANTLY, MAINTAINING,
                    MAINTAINING_REDUNDANTLY, INVARIANT, INVARIANT_REDUNDANTLY -> {
                throw new IllegalArgumentException(
                    "Loop invariant clause inside a loop/block/method contract: " + clause);
            }
            default -> throw new IllegalArgumentException(
                "Unsupported clause kind: " + clause.getKind() + " " + clause);
        }
    }

    private static void handleMultiClause(TextualJMLSpecCase specCase, JmlMultiExprClause clause,
            boolean loopContract) {
        switch (clause.getKind().getValue()) {
            case ASSIGNABLE, ASSIGNABLE_REDUNDANTLY, MODIFIABLE, MODIFIABLE_REDUNDANTLY, MODIFIES,
                    MODIFIES_REDUNDANTLY -> {
                List<String> heaps = heaps(clause.getHeaps());
                addHeapClause(specCase, ASSIGNABLE, heaps, new JmlAst(clause),
                    OriginTermLabel.SpecType.ASSIGNABLE);
            }
            case ASSIGNABLE_FREE -> {
                List<String> heaps = heaps(clause.getHeaps());
                addHeapClause(specCase, ASSIGNABLE_FREE, heaps, new JmlAst(clause),
                    OriginTermLabel.SpecType.ASSIGNABLE_FREE);
            }
            case ACCESSIBLE, CALLABLE, CALLABLE_REDUNDANTLY -> {
                List<String> heaps = heaps(clause.getHeaps());
                var name = clause.getName();
                if (name.isPresent()) {
                    throw new ParserException(
                        "A depends clause is not a clause of a specification case",
                        colonLocation(clause, name.get()));
                }
                addHeapClause(specCase, ACCESSIBLE, heaps, new JmlAst(clause),
                    OriginTermLabel.SpecType.ACCESSIBLE);
            }
            case MEASURED_BY -> {
                for (Expression expr : clause.getExpressions()) {
                    specCase.addClause(MEASURED_BY, JmlAst.createLabeled(expr,
                        OriginTermLabel.SpecType.MEASURED_BY, true));
                }
            }
            case DIVERGES, DIVERGES_REDUNDANTLY -> {
                for (Expression expr : clause.getExpressions()) {
                    specCase.addClause(DIVERGES, new JmlAst(expr));
                }
            }
            default -> throw new IllegalArgumentException(
                "Unsupported clause kind: " + clause.getKind() + " " + clause);
        }
    }

    private static Location colonLocation(JmlMultiExprClause clause, SimpleName label) {
        Location start = new JmlAst(clause).getLocation();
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
        switch (clause.getKind().getValue()) {
            case BREAKS, BREAKS_REDUNDANTLY -> {
                specCase.addClause(BREAKS, JmlAst.createLabeled(clause,
                    OriginTermLabel.SpecType.BREAKS, true));
            }
            case CONTINUES, CONTINUES_REDUNDANTLY -> {
                specCase.addClause(CONTINUES, JmlAst.createLabeled(clause,
                    OriginTermLabel.SpecType.CONTINUES, true));
            }
            default -> throw new IllegalArgumentException(
                "Unsupported labeled clause kind: " + clause.getKind());
        }
    }

    private static void handleSignalsClause(TextualJMLSpecCase specCase, JmlSignalsClause clause) {
        specCase.addClause(SIGNALS, JmlAst.createLabeled(clause,
            OriginTermLabel.SpecType.SIGNALS, true));
    }

    private static void handleSignalsOnlyClause(TextualJMLSpecCase specCase,
            JmlSignalsOnlyClause clause) {
        specCase.addClause(SIGNALS_ONLY, JmlAst.createLabeled(clause,
            OriginTermLabel.SpecType.SIGNALS_ONLY, true));
    }

    private static void handleInfFlowClause(TextualJMLSpecCase specCase, JmlInfFlowClause clause,
            boolean loopContract) {
        switch (clause.getKind().getValue()) {
            case SEPARATES, LOOP_SEPARATES, DETERMINES, LOOP_DETERMINES -> {
                specCase.addClause(INFORMATION_FLOW, new JmlAst(clause));
            }
            default -> throw new IllegalArgumentException(
                "Unsupported information flow clause kind: " + clause.getKind());
        }
    }

    private static void handleLoopSpecClause(TextualJMLLoopSpec loopSpec, JmlClause clause) {
        if (clause instanceof JmlSimpleExprClause simple) {
            switch (simple.getKind().getValue()) {
                case LOOP_INVARIANT, LOOP_INVARIANT_REDUNDANTLY, MAINTAINING,
                        MAINTAINING_REDUNDANTLY, INVARIANT, INVARIANT_REDUNDANTLY -> {
                    List<String> heaps = heaps(simple.getHeaps());
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INVARIANT, new Name(heap),
                            JmlAst.createLabeled(simple.getExpression(),
                                OriginTermLabel.SpecType.LOOP_INVARIANT, true));
                    }
                }
                case LOOP_INVARIANT_FREE -> {
                    List<String> heaps = heaps(simple.getHeaps());
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INVARIANT_FREE,
                            new Name(heap), JmlAst.createLabeled(simple.getExpression(),
                                OriginTermLabel.SpecType.LOOP_INVARIANT_FREE, true));
                    }
                }
                case DECREASES, DECREASING, DECREASES_REDUNDANTLY -> {
                    loopSpec.setVariant(JmlAst.createLabeled(simple.getExpression(),
                        OriginTermLabel.SpecType.DECREASES, true));
                }
                default -> throw new IllegalArgumentException(
                    "Unsupported loop specification clause kind: " + simple.getKind());
            }
        } else if (clause instanceof JmlMultiExprClause multi) {
            switch (multi.getKind().getValue()) {
                case ASSIGNABLE, ASSIGNABLE_REDUNDANTLY, MODIFIABLE, MODIFIABLE_REDUNDANTLY,
                        MODIFIES, MODIFIES_REDUNDANTLY -> {
                    List<String> heaps = heaps(multi.getHeaps());
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.ASSIGNABLE, new Name(heap),
                            JmlAst.createLabeled(multi, OriginTermLabel.SpecType.ASSIGNABLE,
                                true));
                    }
                }
                case ASSIGNABLE_FREE -> {
                    List<String> heaps = heaps(multi.getHeaps());
                    for (String heap : heaps) {
                        loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.ASSIGNABLE_FREE,
                            new Name(heap), JmlAst.createLabeled(multi,
                                OriginTermLabel.SpecType.ASSIGNABLE_FREE, true));
                    }
                }
                default -> throw new IllegalArgumentException(
                    "Unsupported loop specification clause kind: " + multi.getKind());
            }
        } else if (clause instanceof JmlInfFlowClause infFlow) {
            switch (infFlow.getKind().getValue()) {
                case DETERMINES, LOOP_DETERMINES -> {
                    loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                        HeapLDT.BASE_HEAP_NAME, new JmlAst(infFlow));
                }
                case SEPARATES, LOOP_SEPARATES -> {
                    loopSpec.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                        new JmlAst(infFlow));
                }
                default -> throw new IllegalArgumentException(
                    "Unsupported information flow clause kind: " + infFlow.getKind());
            }
        } else {
            throw new IllegalArgumentException("Unsupported loop specification clause: "
                + clause.getClass().getSimpleName() + " " + clause);
        }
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
            List<String> heaps, JmlAst ast, OriginTermLabel.SpecType specType) {
        for (String heap : heaps) {
            specCase.addClause(kind, new Name(heap),
                JmlAst.createLabeled(ast.node(), specType, true));
        }
    }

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
}
