/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser.builder;

import java.io.IOException;
import java.math.BigInteger;
import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;
import java.util.Objects;
import java.util.function.Supplier;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.expression.literal.RealLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.StringLiteral;
import de.uka.ilkd.key.ldt.*;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.label.TermLabel;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ParametricSortDecl;
import de.uka.ilkd.key.logic.sort.ParametricSortInstance;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.nparser.JavaKeYLexer;
import de.uka.ilkd.key.nparser.JavaKeYParser;
import de.uka.ilkd.key.nparser.JavaKeYParser.DoubleLiteralContext;
import de.uka.ilkd.key.nparser.JavaKeYParser.FloatLiteralContext;
import de.uka.ilkd.key.nparser.JavaKeYParser.RealLiteralContext;
import de.uka.ilkd.key.parser.NotDeclException;
import de.uka.ilkd.key.pp.AbbrevMap;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.util.Debug;
import de.uka.ilkd.key.util.ExceptionTools;
import de.uka.ilkd.key.util.parsing.BuildingException;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.TermCreationException;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.ParsableVariable;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;
import org.key_project.util.java.StringUtil;
import org.key_project.util.parsing.Position;

import edu.kit.kastel.formal.mixfix.MixFixException;
import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * This visitor creates expression from {@link de.uka.ilkd.key.nparser.KeyAst.Term}. You should use
 * the facade {@link de.uka.ilkd.key.nparser.KeyIO#parseExpression(String)} for term parsing.
 *
 * @author weigl
 */
public class ExpressionBuilder extends DefaultBuilder {
    public static final Logger LOGGER = LoggerFactory.getLogger(ExpressionBuilder.class);

    public static final String NO_HEAP_EXPRESSION_BEFORE_AT_EXCEPTION_MESSAGE =
        "Expecting select term before '@', not: ";

    /**
     * The current abbreviation used for resolving "@name" terms.
     */
    private AbbrevMap abbrevMap;

    /**
     * Altlast.
     */
    private JTerm quantifiedArrayGuard;

    /**
     * A list of terms, that are marked for having an already set heap.
     */
    private final List<JTerm> explicitHeap = new LinkedList<>();

    /**
     *
     */
    protected boolean javaSchemaModeAllowed = false;

    /**
     * Whether {@link #visitTerm(JavaKeYParser.TermContext)} parses terms with the mixfix parser.
     * Set to false only for the ANTLR reference path used in tests and benchmarks.
     */
    private boolean useMixFixForTerms = true;

    public ExpressionBuilder(Services services, NamespaceSet nss) {
        this(services, nss, new Namespace<>());
    }

    public ExpressionBuilder(Services services, NamespaceSet nss,
            Namespace<SchemaVariable> schemaNamespace) {
        super(services, nss);
        setSchemaVariables(schemaNamespace);
    }

    public static JTerm updateOrigin(JTerm t, ParserRuleContext ctx, Services services) {
        try {
            t = services.getTermFactory().createTermWithOrigin(t,
                ctx.start.getTokenSource().getSourceName() + "@" + ctx.start.getLine()
                    + ":" + ctx.start.getCharPositionInLine() + 1);
        } catch (ClassCastException ignored) {
        }
        return t;
    }

    /**
     * Given a raw modality string, this function trims the modality information.
     *
     * @param raw non-null string
     * @return non-null string
     */
    public static String trimJavaBlock(String raw) {
        if (raw.startsWith("\\<")) {
            return StringUtil.trim(raw, "\\<>");
        }
        if (raw.startsWith("\\[")) {
            return StringUtil.trim(raw, "\\[]");
        }
        int end = raw.length() - (raw.endsWith("\\endmodality") ? "\\endmodality".length() : 0);
        int start = 0;
        if (raw.startsWith("\\throughout_transaction")) {
            start = "\\throughout_transaction".length();
        } else if (raw.startsWith("\\diamond_transaction")) {
            start = "\\diamond_transaction".length();
        } else if (raw.startsWith("\\diamond")) {
            start = "\\diamond".length();
        } else if (raw.startsWith("\\box_transaction")) {
            start = "\\box_transaction".length();
        } else if (raw.startsWith("\\box")) {
            start = "\\box".length();
        } else if (raw.startsWith("\\throughout")) {
            start = "\\throughout".length();
        } else if (raw.startsWith("\\modality")) {
            start = raw.indexOf('}') + 1;
        }
        return raw.substring(start, end);
    }

    /**
     * Given a raw modality string, this method determines the operator name.
     */
    public static String operatorOfJavaBlock(String raw) {
        if (raw.startsWith("\\<")) {
            return "diamond";
        }
        if (raw.startsWith("\\[")) {
            return "box";
        }
        if (raw.startsWith("\\diamond_transaction")) {
            return "diamond_transaction";
        }
        if (raw.startsWith("\\box_transaction")) {
            return "box_transaction";
        }
        if (raw.startsWith("\\diamond")) {
            return "diamond";
        }
        if (raw.startsWith("\\box")) {
            return "box";
        }
        if (raw.startsWith("\\throughout_transaction")) {
            return "throughout_transaction";
        }
        if (raw.startsWith("\\throughout")) {
            return "throughout";
        }
        if (raw.startsWith("\\modality")) {
            int start = raw.indexOf('{') + 1;
            int end = raw.indexOf('}');
            return raw.substring(start, end);
        }
        return "n/a";
    }

    private static boolean isSelectTerm(JTerm term) {
        return term.op() instanceof ParametricFunctionInstance pfi
                && pfi.getBase().name().toString().equals("select") && term.arity() == 3;
    }

    @Override
    public JTerm visitParallel_term(JavaKeYParser.Parallel_termContext ctx) {
        List<JTerm> t = mapOf(ctx.elementary_update_term());
        JTerm a = t.get(0);
        for (int i = 1; i < t.size(); i++) {
            a = getTermFactory().createTerm(UpdateJunctor.PARALLEL_UPDATE, a, t.get(i));
        }
        return updateOrigin(a, ctx, services);
    }

    @Override
    public JTerm visitTermEOF(JavaKeYParser.TermEOFContext ctx) {
        return accept(ctx.term());
    }

    public void setUseMixFixForTerms(boolean useMixFixForTerms) {
        this.useMixFixForTerms = useMixFixForTerms;
    }

    @Override
    public JTerm visitTerm(JavaKeYParser.TermContext ctx) {
        if (!useMixFixForTerms) {
            return accept(ctx.parallel_term());
        }
        List<Token> tokens = MixFixResolver.extractTokens(ctx);
        try {
            return parseExpressionWithMixFix(tokens);
        } catch (MixFixException e) {
            throw mixFixBuildingException(e);
        }
    }

    @Override
    public JTerm visitMixfix(JavaKeYParser.MixfixContext ctx) {
        List<Token> tokens = services.mixFixResolver.extractMixfixTokens(ctx);
        try {
            return parseExpressionWithMixFix(tokens);
        } catch (MixFixException e) {
            throw mixFixBuildingException(e);
        }
    }

    /**
     * Parses the given token stream with the mixfix parser and translates the resulting tree to a
     * term.
     *
     * @param tokens the expression tokens, without EOF
     * @return the resulting term
     * @throws MixFixException if the mixfix parser rejects the token stream
     */
    public JTerm parseExpressionWithMixFix(List<Token> tokens) throws MixFixException {
        MixFixAst ast = services.mixFixResolver.parseExpression(tokens);
        return translateMixFix(ast, tokens);
    }

    public static BuildingException mixFixBuildingException(MixFixException e) {
        Object val = e.getToken();
        if (val instanceof Token token) {
            return new BuildingException(token, "Mixfix parser error", e);
        } else {
            return new BuildingException(e);
        }
    }

    private JTerm translateMixFix(MixFixAst node, List<Token> tokens) {
        return switch (node.getKind()) {
            case LITERAL -> translateMixFixLiteral(node, tokens);
            case CUSTOM_CALL -> translateMixFixCustomCall(node, tokens);
            case UNARY -> translateMixFixUnary(node, tokens);
            case BINARY -> translateMixFixBinary(node, tokens);
            case BOUND_VARS -> throw new IllegalStateException(
                "Bound variables cannot be translated as terms");
            case SORT -> throw new IllegalStateException("Sorts cannot be translated as terms");
            case MODALITY -> translateMixFixModality(node, tokens);
            case QUANTIFIER -> translateMixFixQuantifier(node, tokens);
            case IF_THEN_ELSE -> translateMixFixIfThenElse(node, tokens);
            case SUBSTITUTION -> translateMixFixSubstitution(node, tokens);
            case UPDATE -> translateMixFixUpdate(node, tokens);
            case CAST -> translateMixFixCast(node, tokens);
            case ABBREVIATION -> translateMixFixAbbreviation(node, tokens);
            case LABELED -> translateMixFixLabeled(node, tokens);
            case LABELS, SORT_ARGS, TOKEN_RANGE, CALL_TAIL -> throw new IllegalStateException(
                "Helper node cannot be translated as a term");
            case IF_EX_THEN_ELSE -> translateMixFixIfEx(node, tokens);
            case LOCSET -> translateMixFixLocset(node, tokens);
            case LOCATION -> translateMixFixLocation(node, tokens);
            case ACCESS -> translateMixFixAccess(node, tokens);
            case ATTRIBUTE -> translateMixFixAttributePostfix(node, tokens);
            case INDEX_ACCESS -> translateMixFixIndexAccess(node, tokens);
            case HEAP_UPDATE -> translateMixFixHeapUpdate(node, tokens);
            case HEAP_TERM -> translateMixFixHeapTerm(node, tokens);
            case STAR_ACCESS -> translateMixFixStarAccess(node, tokens);
            case HEAP_REPLACE -> translateMixFixHeapReplace(node, tokens);
        };
    }

    private JTerm translateMixFixModality(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm sub = translateMixFix(node.child(0), tokens);
        PairOfStringAndJavaBlock sjb = getJavaBlock(node.getToken());
        Operator op;
        if (sjb.opName.charAt(0) == '#') {
            JModality.JavaModalityKind kind =
                (JModality.JavaModalityKind) schemaVariables().lookup(new Name(sjb.opName));
            op = JModality.getModality(kind, sjb.javaBlock);
        } else {
            JModality.JavaModalityKind kind = JModality.JavaModalityKind.getKind(sjb.opName);
            op = JModality.getModality(kind, sjb.javaBlock);
        }
        if (op == null) {
            semanticError(ctx, "Unknown modal operator: " + sjb.opName);
        }
        Operator finalOp = op;
        return capsulateTf(ctx,
            () -> getTermFactory().createTerm(finalOp, new JTerm[] { sub }, null, null));
    }

    private JTerm translateMixFixQuantifier(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        Operator op = node.getToken().getType() == JavaKeYLexer.FORALL ? Quantifier.ALL
                : Quantifier.EX;
        Namespace<QuantifiableVariable> orig = variables();
        try {
            List<QuantifiableVariable> variables = parseBoundVariables(tokens, node.child(0));
            JTerm body = translateMixFix(node.child(1), tokens);
            return getTermFactory().createTerm(op, ImmutableList.ofFixedSize(body),
                ImmutableList.ofFixedSize(
                    variables.toArray(new QuantifiableVariable[0])),
                null);
        } finally {
            unbindVars(orig);
        }
    }

    private JTerm translateMixFixIfThenElse(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm condition = translateMixFix(node.child(0), tokens);
        if (condition.sort() != JavaDLTheory.FORMULA) {
            semanticError(ctx, "Condition of an \\if-then-else term has to be a formula.");
        }
        JTerm thenBranch = translateMixFix(node.child(1), tokens);
        JTerm elseBranch = translateMixFix(node.child(2), tokens);
        return capsulateTf(ctx, () -> getTermFactory().createTerm(IfThenElse.IF_THEN_ELSE,
            condition, thenBranch, elseBranch));
    }

    private JTerm translateMixFixSubstitution(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        Namespace<QuantifiableVariable> orig = variables();
        JTerm result;
        try {
            QuantifiableVariable v = parseOneBoundVariable(tokens,
                node.child(0).getStart(), node.child(0).getEnd());
            unbindVars(orig);
            if (v instanceof LogicVariable lv) {
                bindVar(lv);
            } else {
                bindVar();
            }
            JTerm replacement = translateMixFix(node.child(1), tokens);
            JTerm body = translateMixFix(node.child(2), tokens);
            try {
                result = getServices().getTermBuilder().subst(WarySubstOp.SUBST, v,
                    replacement, body);
            } catch (Exception e) {
                throw new BuildingException(ctx, e);
            }
        } finally {
            unbindVars(orig);
        }
        return result;
    }

    private JTerm translateMixFixUpdate(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm update = translateMixFix(node.child(0), tokens);
        JTerm operand = translateMixFix(node.child(1), tokens);
        return capsulateTf(ctx, () -> getTermFactory().createTerm(
            UpdateApplication.UPDATE_APPLICATION, update, operand));
    }

    private JTerm translateMixFixCast(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        MixFixAst sortNode = node.child(0);
        Sort sort = parseSort(tokens, sortNode.getStart(), sortNode.getEnd());
        JTerm operand = translateMixFix(node.child(1), tokens);
        ParametricFunctionInstance castSymbol =
            getServices().getJavaDLTheory().getCastSymbol(sort, services);
        return capsulateTf(ctx, () -> getTermFactory().createTerm(castSymbol, operand));
    }

    private JTerm translateMixFixAbbreviation(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        String name = node.getToken().getText();
        JTerm term = abbrevMap.getTerm(name);
        if (term == null) {
            throw new BuildingException(ctx,
                new NotDeclException("abbreviation", name).getMessage());
        }
        return term;
    }

    private JTerm translateMixFixLabeled(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm term = translateMixFix(node.child(0), tokens);
        ImmutableList<TermLabel> labels = parseLabels(tokens, node.child(1));
        if (!labels.isEmpty()) {
            term = getServices().getTermBuilder().addLabel(term, labels);
        }
        return updateOrigin(term, ctx, services);
    }

    private ImmutableList<TermLabel> parseLabels(List<Token> tokens, MixFixAst node) {
        List<TermLabel> result = new java.util.ArrayList<>();
        int i = node.getStart();
        int end = node.getEnd();
        while (i < end) {
            Token nameToken = tokens.get(i++);
            String labelName = nameToken.getText();
            List<String> parameters = new java.util.ArrayList<>();
            if (i < end && tokens.get(i).getType() == JavaKeYLexer.LPAREN) {
                i++;
                while (i < end && tokens.get(i).getType() != JavaKeYLexer.RPAREN) {
                    Token t = tokens.get(i++);
                    if (t.getType() == JavaKeYLexer.STRING_LITERAL) {
                        String text = t.getText();
                        parameters.add(text.substring(1, text.length() - 1));
                    }
                }
                if (i < end && tokens.get(i).getType() == JavaKeYLexer.RPAREN) {
                    i++;
                }
            }
            TermLabel label = null;
            try {
                SchemaVariable var = schemaVariables().lookup(new Name(labelName));
                if (var instanceof TermLabel) {
                    label = (TermLabel) var;
                }
                if (label == null) {
                    label = getServices().getProfile().getTermLabelManager()
                            .parseLabel(labelName, parameters, getServices());
                }
            } catch (Exception ex) {
                throw new BuildingException(nameToken, ex.getMessage(), ex);
            }
            if (label != null) {
                result.add(label);
            }
            if (i < end && tokens.get(i).getType() == JavaKeYLexer.COMMA) {
                i++;
            }
        }
        return ImmutableList.fromList(result);
    }

    private JTerm translateMixFixIfEx(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        Namespace<QuantifiableVariable> orig = variables();
        try {
            List<QuantifiableVariable> exVars = parseBoundVariables(tokens, node.child(0));
            JTerm condition = translateMixFix(node.child(1), tokens);
            if (condition.sort() != JavaDLTheory.FORMULA) {
                semanticError(ctx,
                    "Condition of an \\ifEx-then-else term has to be a formula.");
            }
            JTerm thenBranch = translateMixFix(node.child(2), tokens);
            JTerm elseBranch = translateMixFix(node.child(3), tokens);
            return getTermFactory().createTerm(IfExThenElse.IF_EX_THEN_ELSE,
                new JTerm[] { condition, thenBranch, elseBranch },
                ImmutableList.fromList(exVars), null);
        } finally {
            unbindVars(orig);
        }
    }

    private JTerm translateMixFixLocset(MixFixAst node, List<Token> tokens) {
        List<JTerm> terms = new java.util.ArrayList<>();
        for (MixFixAst location : node.getChildren()) {
            terms.add(translateMixFixLocation(location, tokens));
        }
        return getServices().getTermBuilder().union(terms);
    }

    private JTerm translateMixFixLocation(MixFixAst node, List<Token> tokens) {
        JTerm obj = translateMixFix(node.child(0), tokens);
        JTerm field = translateMixFix(node.child(1), tokens);
        return getServices().getTermBuilder().singleton(obj, field);
    }

    private JTerm translateMixFixAccess(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        int accessFlags = node.getOperatorType();
        List<MixFixAst> children = node.getChildren();
        int idx = 0;
        MixFixAst qualifierNode = null;
        MixFixAst sortArgsNode = null;
        MixFixAst callTail = null;
        if ((accessFlags & MixFixAst.ACCESS_QUALIFIER) != 0) {
            qualifierNode = children.get(idx++);
        }
        if ((accessFlags & MixFixAst.ACCESS_SORT_ARGS) != 0) {
            sortArgsNode = children.get(idx++);
        }
        if ((accessFlags & MixFixAst.ACCESS_CALL) != 0) {
            callTail = children.get(idx++);
        }
        List<MixFixAst> attributes = children.subList(idx, children.size());
        String qualifier = qualifierNode == null ? null
                : tokenRangeText(tokens, qualifierNode.getStart(), qualifierNode.getEnd());
        String rawFirstName = node.getToken().getText();

        JTerm javaTerm = translateAccessAsJava(ctx, rawFirstName, qualifier, attributes,
            callTail != null, tokens);
        if (javaTerm != null) {
            return javaTerm;
        }

        List<Sort> genericSorts = sortArgsNode == null ? null
                : parseMixFixSortArgs(tokens, sortArgsNode);
        ImmutableList<QuantifiableVariable> boundVars = null;
        Namespace<QuantifiableVariable> orig = null;
        JTerm[] args = null;
        if (callTail != null) {
            List<MixFixAst> callChildren = callTail.getChildren();
            int callOffset = 0;
            if ((callTail.getOperatorType() & MixFixAst.CALL_BOUND_VARS) != 0) {
                orig = variables();
                List<QuantifiableVariable> bv =
                    parseBoundVariables(tokens, callChildren.get(callOffset++));
                boundVars = ImmutableList.ofFixedSize(
                    bv.toArray(new QuantifiableVariable[0]));
            }
            try {
                args = translateMixFixCallTailArgs(callTail, tokens);
            } finally {
                if (orig != null) {
                    unbindVars(orig);
                }
            }
        }

        String firstName = rawFirstName;
        Operator op;
        if ("skip".equals(firstName)) {
            op = UpdateJunctor.SKIP;
        } else if (firstName.endsWith(LIMIT_SUFFIX)) {
            firstName = firstName.substring(0, firstName.length() - LIMIT_SUFFIX.length());
            String limitedName = qualifier == null ? firstName : qualifier + "::" + firstName;
            op = lookupVarfuncId(ctx, limitedName, null);
            if (ObserverFunction.class.isAssignableFrom(op.getClass())) {
                op = getServices().getSpecificationRepository()
                        .limitObs((ObserverFunction) op).first;
            } else {
                semanticError(ctx, "Cannot can be limited: " + op);
            }
        } else {
            if (qualifier != null) {
                firstName = qualifier + "::" + firstName;
            }
            op = lookupMixFixAccessOperator(ctx, firstName, genericSorts);
        }

        JTerm current;
        Operator finalOp = op;
        if (op instanceof ParsableVariable) {
            if (args != null) {
                semanticError(ctx, "You used the variable `%s` like a predicate or function.", op);
            }
            if (boundVars != null) {
                addWarning(ctx, "Bounded variable are ignored on a variable");
            }
            current = termForParsedVariable((ParsableVariable) op, ctx);
        } else {
            if (boundVars == null) {
                JTerm[] finalArgs = args;
                current = capsulateTf(ctx,
                    () -> getTermFactory().createTerm(finalOp, finalArgs));
            } else {
                assert op instanceof Function;
                JTerm[] finalArgs = args == null ? new JTerm[0] : args;
                for (int i = 0; i < finalArgs.length; i++) {
                    if (i < op.arity() && !op.bindVarsAt(i)) {
                        for (QuantifiableVariable qv : finalArgs[i].freeVars()) {
                            if (boundVars.contains(qv)) {
                                semanticError(ctx,
                                    "Building function term " + op
                                        + " with bound variables failed: " + "Variable " + qv
                                        + " must not occur free in subterm " + finalArgs[i]);
                            }
                        }
                    }
                }
                ImmutableList<QuantifiableVariable> finalBoundVars = boundVars;
                current = capsulateTf(ctx,
                    () -> getTermFactory().createTerm(finalOp, finalArgs, finalBoundVars, null));
            }
        }
        return applyMixFixAttributes(current, attributes, tokens);
    }

    private Operator lookupMixFixAccessOperator(ParserRuleContext ctx, String name,
            List<Sort> genericSorts) {
        if (genericSorts == null) {
            return lookupMixFixOperator(ctx, name);
        }
        Name n = new Name(name);
        Operator[] operators = { schemaVariables().lookup(n), variables().lookup(n),
            programVariables().lookup(new ProgramElementName(name)), functions().lookup(n),
            AbstractTermTransformer.name2metaop(name) };
        for (Operator op : operators) {
            if (op != null) {
                semanticError(ctx, "The operator %s expect no generic arguments", op.name());
            }
        }
        ParametricFunctionDecl decl = nss.parametricFunctions().lookup(n);
        if (decl == null) {
            semanticError(ctx, "Could not find parametric function: %s", n);
        }
        if (genericSorts.size() != decl.getParameters().size()) {
            semanticError(ctx, "Expected %d generic arguments, got %d",
                decl.getParameters().size(), genericSorts.size());
        }
        ImmutableList<GenericArgument> genericArgs = ImmutableList.nil();
        for (int i = genericSorts.size() - 1; i >= 0; i--) {
            genericArgs = genericArgs.prepend(new GenericArgument(genericSorts.get(i)));
        }
        return ParametricFunctionInstance.get(decl, genericArgs, services);
    }

    private JTerm[] translateMixFixCallTailArgs(MixFixAst callTail, List<Token> tokens) {
        List<MixFixAst> children = callTail.getChildren();
        int offset =
            (callTail.getOperatorType() & MixFixAst.CALL_BOUND_VARS) != 0 ? 1 : 0;
        JTerm[] args = new JTerm[children.size() - offset];
        for (int i = 0; i < args.length; i++) {
            args[i] = translateMixFix(children.get(offset + i), tokens);
        }
        return args;
    }

    private List<Sort> parseMixFixSortArgs(List<Token> tokens, MixFixAst node) {
        List<Sort> result = new java.util.ArrayList<>();
        int start = node.getStart() + 1;
        int end = node.getEnd() - 1;
        int segmentStart = start;
        int depth = 0;
        for (int i = start; i < end; i++) {
            int type = tokens.get(i).getType();
            if (type == JavaKeYLexer.LESS) {
                depth++;
            } else if (type == JavaKeYLexer.GREATER || type == JavaKeYLexer.GREATER_CONTD) {
                if (depth > 0) {
                    depth--;
                }
            } else if (type == JavaKeYLexer.COMMA && depth == 0) {
                result.add(parseSort(tokens, segmentStart, i));
                segmentStart = i + 1;
            }
        }
        if (segmentStart < end) {
            result.add(parseSort(tokens, segmentStart, end));
        }
        return result;
    }

    private record AttrParts(MixFixAst sortNode, MixFixAst callTail, MixFixAst heapNode) {
    }

    private static AttrParts splitAttributeParts(MixFixAst attr) {
        int flags = attr.getOperatorType();
        List<MixFixAst> children = attr.getChildren();
        int idx = (flags & MixFixAst.ATTR_HAS_BASE) != 0 ? 1 : 0;
        MixFixAst sortNode = null;
        if ((flags & MixFixAst.ATTR_COMPLEX) != 0) {
            sortNode = children.get(idx++);
        }
        MixFixAst callTail = null;
        if ((flags & MixFixAst.ATTR_CALL) != 0) {
            callTail = children.get(idx++);
        }
        MixFixAst heapNode = null;
        if ((flags & MixFixAst.ATTR_HEAP) != 0) {
            heapNode = children.get(idx++);
        }
        return new AttrParts(sortNode, callTail, heapNode);
    }

    private JTerm applyMixFixAttributes(JTerm current, List<MixFixAst> attributes,
            List<Token> tokens) {
        for (MixFixAst attr : attributes) {
            current = applyMixFixAttribute(current, attr, tokens,
                attr == attributes.get(attributes.size() - 1));
            if ((attr.getOperatorType() & MixFixAst.ATTR_STAR) != 0) {
                return current;
            }
        }
        return current;
    }

    private JTerm applyMixFixAttribute(JTerm current, MixFixAst attr, List<Token> tokens) {
        return applyMixFixAttribute(current, attr, tokens, true);
    }

    private JTerm applyMixFixAttribute(JTerm current, MixFixAst attr, List<Token> tokens,
            boolean isLast) {
        int flags = attr.getOperatorType();
        ParserRuleContext ctx = syntheticContext(tokens, attr);
        if ((flags & MixFixAst.ATTR_STAR) != 0) {
            current = services.getTermBuilder().allFields(current);
            if (!isLast) {
                addWarning("");
            }
            return current;
        }
        AttrParts parts = splitAttributeParts(attr);
        String memberName = attr.getToken().getText();
        if ((flags & MixFixAst.ATTR_COMPLEX) != 0) {
            String classRef = tokenRangeText(tokens, parts.sortNode.getStart(),
                parts.sortNode.getEnd());
            boolean isCall = parts.callTail != null;
            JTerm[] sfxargs =
                isCall ? translateMixFixCallTailArgs(parts.callTail, tokens) : null;
            if (isCall) {
                KeYJavaType kjt = getTypeByClassName(classRef);
                if (kjt == null) {
                    semanticError(ctx, "Could not find sort for %s", classRef);
                }
                assert kjt != null;
                classRef = kjt.getFullName();
                current = getServices().getJavaInfo().getProgramMethodTerm(current, memberName,
                    sfxargs, classRef, false);
            } else {
                Operator op = getAttributeInPrefixSort(getTypeByClassName(classRef).getSort(),
                    classRef + JavaDLFieldNames.SEPARATOR + memberName);
                current = createAttributeTerm(current, op, ctx);
            }
            if (current == null) {
                final Sort sort = lookupSort(classRef);
                if (sort == null) {
                    semanticError(ctx, "Could not find matching sort for %s", classRef);
                }
                KeYJavaType kjt = getServices().getJavaInfo().getKeYJavaType(sort);
                if (kjt == null) {
                    semanticError(ctx,
                        "Found logic sort for %s but no corresponding java type!", classRef);
                }
            }
        } else {
            Sort seqSort = lookupSort("Seq");
            if (current.sort() == seqSort) {
                if ("length".equals(memberName)) {
                    return getServices().getTermBuilder().seqLen(current);
                }
                semanticError(ctx,
                    "There is no attribute '%s'for sequences (Seq), only 'length' is supported.",
                    memberName);
            } else if (current.sort() instanceof ParametricSortInstance psi
                    && psi.getBase() == services.getTypeConverter().getPSeqLDT().targetSort()) {
                if ("length".equals(memberName)) {
                    return getServices().getTermBuilder().pseqLen(current);
                }
                semanticError(ctx,
                    "There is no attribute '%s'for parametric sequences (PSeq), "
                        + "only 'length' is supported.",
                    memberName);
            } else {
                boolean isCall = parts.callTail != null;
                JTerm[] sfxargs =
                    isCall ? translateMixFixCallTailArgs(parts.callTail, tokens) : null;
                if (isCall) {
                    String classRef = current.sort().name().toString();
                    KeYJavaType kjt = getTypeByClassName(classRef);
                    if (kjt == null) {
                        semanticError(ctx, "Could not find sort for %s", classRef);
                    }
                    assert kjt != null;
                    classRef = kjt.getFullName();
                    current = getServices().getJavaInfo().getProgramMethodTerm(current,
                        memberName, sfxargs, classRef, true);
                } else {
                    Operator op = getAttributeInPrefixSort(current.sort(), memberName);
                    current = createAttributeTerm(current, op, ctx);
                }
            }
        }
        if (parts.heapNode != null) {
            JTerm heap = translateMixFix(parts.heapNode, tokens);
            current = replaceHeap(current, heap, ctx);
        }
        return current;
    }

    private JTerm translateAccessAsJava(ParserRuleContext ctx, String firstName,
            String qualifier, List<MixFixAst> attributes, boolean hasCall,
            List<Token> tokens) {
        if (!isPackage(firstName) && !isClass(firstName)) {
            return null;
        }
        String javaPackage = isPackage(firstName) ? firstName : "";
        boolean startWithPackage = isPackage(firstName);
        String javaClass = isClass(firstName) ? firstName : "";
        int currentSuffix = 0;
        while (startWithPackage && currentSuffix < attributes.size()) {
            MixFixAst attr = attributes.get(currentSuffix);
            if (!isSimpleAttribute(attr) || hasHeap(attr)) {
                break;
            }
            String cur = attr.getToken().getText();
            if (isPackage(javaPackage + "." + cur)) {
                javaPackage += "." + cur;
                currentSuffix++;
            } else {
                break;
            }
        }
        while (currentSuffix < attributes.size()) {
            MixFixAst attr = attributes.get(currentSuffix);
            if (!isSimpleAttribute(attr) || hasHeap(attr)) {
                break;
            }
            String cur = attr.getToken().getText();
            String candidate = javaClass.isEmpty() ? cur : (javaClass + "." + cur);
            if (isClass(javaPackage + (javaPackage.isEmpty() ? "" : ".") + candidate)) {
                javaClass = candidate;
                currentSuffix++;
            } else {
                break;
            }
        }
        KeYJavaType kjt =
            getTypeByClassName(javaPackage + (javaPackage.isEmpty() ? "" : ".") + javaClass);
        if (hasCall) {
            addWarning("Call of package or class");
        }
        JTerm current = null;
        for (int i = currentSuffix; i < attributes.size(); i++) {
            MixFixAst attr = attributes.get(i);
            AttrParts parts = splitAttributeParts(attr);
            if (isSimpleAttribute(attr)) {
                String attributeName = attr.getToken().getText();
                ProgramVariable maybeAttr = getJavaInfo().getAttribute(attributeName, kjt);
                if (maybeAttr != null) {
                    Operator op = getAttributeInPrefixSort(kjt.getSort(), attributeName);
                    current = createAttributeTerm(current, op, ctx);
                } else {
                    IProgramMethod pm = getStaticQuery(kjt, attributeName);
                    if (pm != null) {
                        JTerm[] args = parts.callTail == null ? new JTerm[0]
                                : translateMixFixCallTailArgs(parts.callTail, tokens);
                        current = getJavaInfo().getStaticProgramMethodTerm(attributeName, args,
                            kjt.getFullName());
                    } else {
                        semanticError(ctx, "Unknown java attribute: %s", attributeName);
                    }
                    addWarning("");
                    return current;
                }
            } else if ((attr.getOperatorType() & MixFixAst.ATTR_COMPLEX) != 0) {
                String className = tokenRangeText(tokens, parts.sortNode.getStart(),
                    parts.sortNode.getEnd());
                String attributeName = attr.getToken().getText();
                JTerm[] args = parts.callTail == null ? new JTerm[0]
                        : translateMixFixCallTailArgs(parts.callTail, tokens);
                current = getServices().getJavaInfo().getStaticProgramMethodTerm(attributeName,
                    args, className);
                if (current == null) {
                    final Sort sort = lookupSort(className);
                    if (sort == null) {
                        semanticError(ctx, "Could not find matching sort for " + className);
                    }
                    kjt = getServices().getJavaInfo().getKeYJavaType(sort);
                    if (kjt == null) {
                        semanticError(ctx, "Found logic sort for " + className
                            + " but no corresponding java type!");
                    }
                }
                return current;
            }
        }
        return current;
    }

    private static boolean isSimpleAttribute(MixFixAst attr) {
        int flags = attr.getOperatorType();
        return (flags & (MixFixAst.ATTR_STAR | MixFixAst.ATTR_COMPLEX)) == 0;
    }

    private static boolean hasHeap(MixFixAst attr) {
        return (attr.getOperatorType() & MixFixAst.ATTR_HEAP) != 0;
    }

    private JTerm translateMixFixAttributePostfix(MixFixAst node, List<Token> tokens) {
        JTerm base = translateMixFix(node.child(0), tokens);
        return applyMixFixAttribute(base, node, tokens);
    }

    private JTerm translateMixFixIndexAccess(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm term = translateMixFix(node.child(0), tokens);
        JTerm indexTerm = translateMixFix(node.child(1), tokens);
        boolean hasRange = (node.getOperatorType() & MixFixAst.BRACKET_HAS_RANGE) != 0;
        JTerm rangeTo = hasRange ? translateMixFix(node.child(2), tokens) : null;
        boolean sequenceAccess = term.sort().name().toString().equalsIgnoreCase("seq");
        if (sequenceAccess) {
            if (rangeTo != null) {
                semanticError(ctx, "Range access for sequence terms not allowed");
            }
            if (!isIntTerm(indexTerm)) {
                semanticError(ctx,
                    "Expecting term of sort %s as index of sequence %s, but found: %s",
                    IntegerLDT.NAME, term, indexTerm);
            }
            return getServices().getTermBuilder().seqGet(JavaDLTheory.ANY, term, indexTerm);
        }
        if (rangeTo != null) {
            JTerm rangeFrom = indexTerm;
            if (quantifiedArrayGuard == null) {
                semanticError(ctx, "Quantified array expressions are only allowed in locations.");
            }
            LogicVariable indexVar =
                new LogicVariable(new Name("i"), sorts().lookup(new Name("int")));
            JTerm indexVarTerm = capsulateTf(ctx, () -> getTermFactory().createTerm(indexVar));
            Function leq = functions().lookup(new Name("leq"));
            JTerm fromTerm = capsulateTf(ctx,
                () -> getTermFactory().createTerm(leq, rangeFrom, indexVarTerm));
            JTerm toTerm = capsulateTf(ctx,
                () -> getTermFactory().createTerm(leq, indexVarTerm, rangeTo));
            JTerm guardTerm = capsulateTf(ctx,
                () -> getTermFactory().createTerm(Junctor.AND, fromTerm, toTerm));
            quantifiedArrayGuard = capsulateTf(ctx, () -> getTermFactory()
                    .createTerm(Junctor.AND, quantifiedArrayGuard, guardTerm));
        }
        return capsulateTf(ctx,
            () -> getServices().getTermBuilder().dotArr(term, indexTerm));
    }

    private JTerm translateMixFixHeapUpdate(MixFixAst node, List<Token> tokens) {
        JTerm heap = translateMixFix(node.child(0), tokens);
        JTerm target = translateMixFix(node.child(1), tokens);
        JTerm val = translateMixFix(node.child(2), tokens);
        JTerm objectTerm = target.sub(1);
        JTerm fieldTerm = target.sub(2);
        return getServices().getTermBuilder().store(heap, objectTerm, fieldTerm, val);
    }

    private JTerm translateMixFixHeapTerm(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm heap = translateMixFix(node.child(0), tokens);
        String id = node.getToken().getText();
        Function f = functions().lookup(new Name(id));
        if (f == null) {
            semanticError(ctx, "Unknown heap constructor " + id);
        }
        List<JTerm> args = new java.util.ArrayList<>();
        for (int i = 1; i < node.getChildren().size(); i++) {
            args.add(translateMixFix(node.child(i), tokens));
        }
        JTerm[] augmentedArgs = new JTerm[args.size() + 1];
        augmentedArgs[0] = heap;
        for (int i = 0; i < args.size(); i++) {
            augmentedArgs[i + 1] = args.get(i);
        }
        JTerm result = capsulateTf(ctx, () -> getTermFactory().createTerm(f, augmentedArgs));
        if (!result.sort().name().toString().equals("Heap")) {
            semanticError(ctx, id + " is not a heap constructor ");
        }
        return result;
    }

    private JTerm translateMixFixStarAccess(MixFixAst node, List<Token> tokens) {
        return null;
    }

    private JTerm translateMixFixHeapReplace(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm term = translateMixFix(node.child(0), tokens);
        JTerm heap = translateMixFix(node.child(1), tokens);
        return replaceHeap(term, heap, ctx);
    }

    private List<QuantifiableVariable> parseBoundVariables(List<Token> tokens, MixFixAst node) {
        List<QuantifiableVariable> result = new java.util.ArrayList<>();
        int start = node.getStart();
        int end = node.getEnd();
        int segmentStart = start;
        int angleDepth = 0;
        for (int i = start; i < end; i++) {
            int type = tokens.get(i).getType();
            if (type == JavaKeYLexer.LESS) {
                angleDepth++;
            } else if (type == JavaKeYLexer.GREATER || type == JavaKeYLexer.GREATER_CONTD) {
                if (angleDepth > 0) {
                    angleDepth--;
                }
            } else if (type == JavaKeYLexer.COMMA && angleDepth == 0) {
                result.add(parseOneBoundVariable(tokens, segmentStart, i));
                segmentStart = i + 1;
            }
        }
        if (segmentStart < end) {
            result.add(parseOneBoundVariable(tokens, segmentStart, end));
        }
        return result;
    }

    private QuantifiableVariable parseOneBoundVariable(List<Token> tokens, int start, int end) {
        if (start >= end) {
            throw new BuildingException(tokens.get(start), "Missing bound variable", null);
        }
        Token nameToken = tokens.get(end - 1);
        if (!isSimpleIdentToken(nameToken)) {
            throw new BuildingException(nameToken, "Expected variable name", null);
        }
        String id = nameToken.getText();
        Sort sort = end - start > 1 ? parseSort(tokens, start, end - 1) : null;

        SchemaVariable ts = schemaVariables().lookup(new Name(id));
        if (ts != null) {
            if (!(ts instanceof VariableSV)) {
                ParserRuleContext ctx = syntheticContext(tokens, start, end);
                semanticError(ctx,
                    ts + " is not allowed in a quantifier. Note, that you can't "
                        + "use the normal syntax for quantifiers of the form \"\\exists int i;\""
                        + " in taclets. You have to define the variable as a schema variable"
                        + " and use the syntax \"\\exists i;\" instead.");
            }
            bindVar();
            return (QuantifiableVariable) ts;
        }
        if (sort != null) {
            return bindVar(id, sort);
        }
        QuantifiableVariable result = doLookup(new Name(id), variables());
        if (result == null) {
            ParserRuleContext ctx = syntheticContext(tokens, start, end);
            semanticError(ctx, "There is no schema variable or variable named " + id);
        }
        return result;
    }

    private static boolean isSimpleIdentToken(Token token) {
        return token.getType() == JavaKeYLexer.IDENT
                || token.getType() == JavaKeYLexer.MATCH_IDENT;
    }

    private Sort parseSort(List<Token> tokens, int start, int end) {
        SortParser parser = new SortParser(tokens, start, end);
        Sort result = parser.parseSortId();
        if (parser.pos != end) {
            throw new BuildingException(tokens.get(parser.pos),
                "Unexpected token in sort: " + tokens.get(parser.pos).getText(), null);
        }
        return result;
    }

    private final class SortParser {
        private final List<Token> tokens;
        private final int end;
        private int pos;

        SortParser(List<Token> tokens, int start, int end) {
            this.tokens = tokens;
            this.pos = start;
            this.end = end;
        }

        Sort parseSortId() {
            StringBuilder name = new StringBuilder();
            if (pos >= end || !isSimpleIdentToken(tokens.get(pos))) {
                throw new BuildingException(pos < end ? tokens.get(pos) : null,
                    "Expected sort name", null);
            }
            name.append(tokens.get(pos++).getText());
            while (pos < end && tokens.get(pos).getType() == JavaKeYLexer.DOT) {
                pos++;
                if (pos >= end || !isSimpleIdentToken(tokens.get(pos))) {
                    throw new BuildingException(tokens.get(pos - 1),
                        "Expected sort name after '.'", null);
                }
                name.append('.').append(tokens.get(pos++).getText());
            }
            if (pos < end && tokens.get(pos).getType() == JavaKeYLexer.LESS) {
                pos++;
                List<Sort> args = new java.util.ArrayList<>();
                args.add(parseSortId());
                while (pos < end && tokens.get(pos).getType() == JavaKeYLexer.COMMA) {
                    pos++;
                    args.add(parseSortId());
                }
                if (pos >= end || (tokens.get(pos).getType() != JavaKeYLexer.GREATER
                        && tokens.get(pos).getType() != JavaKeYLexer.GREATER_CONTD)) {
                    throw new BuildingException(pos < end ? tokens.get(pos) : null,
                        "Expected '>' in sort arguments", null);
                }
                pos++;
                ParametricSortDecl decl = nss.parametricSorts().lookup(name.toString());
                if (decl == null) {
                    throw new BuildingException(tokens.get(pos - 1),
                        "Could not find polymorphic sort: " + name, null);
                }
                if (args.size() != decl.getParameters().size()) {
                    throw new BuildingException(tokens.get(pos - 1),
                        "Expected " + decl.getParameters().size() + " sort arguments, got "
                            + args.size(),
                        null);
                }
                ImmutableList<GenericArgument> genericArgs = ImmutableList.nil();
                for (int i = args.size() - 1; i >= 0; i--) {
                    genericArgs = genericArgs.prepend(new GenericArgument(args.get(i)));
                }
                return ParametricSortInstance.get(decl, genericArgs, services);
            }

            String primitiveName = name.toString();
            Type t = null;
            if (primitiveName.equals(PrimitiveType.JAVA_BYTE.getName())) {
                t = PrimitiveType.JAVA_BYTE;
                primitiveName = PrimitiveType.JAVA_INT.getName();
            } else if (primitiveName.equals(PrimitiveType.JAVA_CHAR.getName())) {
                t = PrimitiveType.JAVA_CHAR;
                primitiveName = PrimitiveType.JAVA_INT.getName();
            } else if (primitiveName.equals(PrimitiveType.JAVA_SHORT.getName())) {
                t = PrimitiveType.JAVA_SHORT;
                primitiveName = PrimitiveType.JAVA_INT.getName();
            } else if (primitiveName.equals(PrimitiveType.JAVA_INT.getName())) {
                t = PrimitiveType.JAVA_INT;
                primitiveName = PrimitiveType.JAVA_INT.getName();
            } else if (primitiveName.equals(PrimitiveType.JAVA_LONG.getName())) {
                t = PrimitiveType.JAVA_LONG;
                primitiveName = PrimitiveType.JAVA_INT.getName();
            } else if (primitiveName.equals(PrimitiveType.JAVA_BIGINT.getName())) {
                t = PrimitiveType.JAVA_BIGINT;
                primitiveName = PrimitiveType.JAVA_BIGINT.getName();
            }
            Sort sort = lookupSort(primitiveName);
            if (sort == null) {
                throw new BuildingException(tokens.get(pos - 1),
                    "Could not find sort: " + name, null);
            }
            int dimensions = 0;
            while (pos < end && tokens.get(pos).getType() == JavaKeYLexer.EMPTYBRACKETS) {
                dimensions++;
                pos++;
            }
            return dimensions > 0 ? toArraySort(new Pair<>(sort, t), dimensions) : sort;
        }
    }

    private JTerm translateMixFixLiteral(MixFixAst node, List<Token> tokens) {
        Token token = node.getToken();
        ParserRuleContext ctx = syntheticContext(tokens, node);
        String text = tokenRangeText(tokens, node.getStart(), node.getEnd());
        switch (token.getType()) {
            case JavaKeYLexer.TRUE:
                return capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.TRUE));
            case JavaKeYLexer.FALSE:
                return capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.FALSE));
            case JavaKeYLexer.INT_LITERAL, JavaKeYLexer.HEX_LITERAL, JavaKeYLexer.BIN_LITERAL:
                return toZNotation(text);
            case JavaKeYLexer.FLOAT_LITERAL:
                return toFPNotation(text);
            case JavaKeYLexer.DOUBLE_LITERAL:
                return toDFPNotation(text.substring(0, text.length() - 1));
            case JavaKeYLexer.REAL_LITERAL: {
                String txt = text;
                final char last = txt.charAt(txt.length() - 1);
                if (last == 'r' || last == 'R') {
                    txt = txt.substring(0, txt.length() - 1);
                }
                final RealLiteral real = new RealLiteral(txt);
                return getServices().getTermBuilder().rTerm(real.getUnscaledValue(),
                    real.getScale());
            }
            case JavaKeYLexer.STRING_LITERAL: {
                String s = unescapeString(text);
                final String content = s.substring(1, s.length() - 1);
                return getServices().getTypeConverter()
                        .convertToLogicElement(new StringLiteral(StringLiteral.quote(content)));
            }
            case JavaKeYLexer.CHAR_LITERAL: {
                String s = text;
                int intVal;
                if (s.length() == 3) {
                    intVal = s.charAt(1);
                } else {
                    try {
                        intVal = Integer.parseInt(s.substring(3, s.length() - 1), 16);
                    } catch (NumberFormatException ex) {
                        semanticError(ctx, "'" + s + "' is not a valid character.");
                        return null;
                    }
                }
                return getTermFactory().createTerm(functions().lookup(new Name("C")),
                    toZNotation(String.valueOf(intVal)).sub(0));
            }
            case JavaKeYLexer.UTF_EMPTY: {
                var op = services.getTypeConverter().getLocSetLDT().getEmpty();
                return updateOrigin(getTermFactory().createTerm(op), ctx, services);
            }
            default:
                throw new IllegalStateException(
                    "Unsupported literal token: " + token.getText());
        }
    }

    private JTerm translateMixFixCustomCall(MixFixAst node, List<Token> tokens) {
        Function function = node.getFunction();
        JTerm[] args = new JTerm[node.getChildren().size()];
        for (int i = 0; i < args.length; i++) {
            args[i] = translateMixFix(node.child(i), tokens);
        }
        try {
            return args.length == 0 ? getTermFactory().createTerm(function)
                    : getTermFactory().createTerm(function, args);
        } catch (TermCreationException e) {
            throw new BuildingException(e);
        }
    }

    private JTerm translateMixFixUnary(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        JTerm operand = translateMixFix(node.child(0), tokens);
        return switch (node.getOperatorType()) {
            case JavaKeYLexer.NOT ->
                capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.NOT, operand));
            case JavaKeYLexer.MINUS -> applyUnaryMinus(operand, ctx);
            default -> throw new IllegalStateException(
                "Unsupported unary operator: " + node.getToken().getText());
        };
    }

    private JTerm translateMixFixBinary(MixFixAst node, List<Token> tokens) {
        ParserRuleContext ctx = syntheticContext(tokens, node);
        ParserRuleContext rightCtx = syntheticContext(tokens, node.child(1));
        JTerm left = translateMixFix(node.child(0), tokens);
        JTerm right = translateMixFix(node.child(1), tokens);
        int op = node.getOperatorType();
        return switch (op) {
            case JavaKeYLexer.EQV -> binaryTerm(ctx, Equality.EQV, left, right);
            case JavaKeYLexer.IMP -> binaryTerm(ctx, Junctor.IMP, left, right);
            case JavaKeYLexer.OR -> binaryTerm(ctx, Junctor.OR, left, right);
            case JavaKeYLexer.AND -> binaryTerm(ctx, Junctor.AND, left, right);
            case JavaKeYLexer.EQUALS -> binaryTerm(ctx, Equality.EQUALS, left, right);
            case JavaKeYLexer.NOT_EQUALS -> capsulateTf(ctx, () -> getTermFactory()
                    .createTerm(Junctor.NOT, binaryTerm(ctx, Equality.EQUALS, left, right)));
            case JavaKeYLexer.LESS -> binaryLDTSpecificTerm(ctx, rightCtx, "lt", left, right);
            case JavaKeYLexer.LESSEQUAL ->
                binaryLDTSpecificTerm(ctx, rightCtx, "leq", left, right);
            case JavaKeYLexer.GREATER -> binaryLDTSpecificTerm(ctx, rightCtx, "gt", left, right);
            case JavaKeYLexer.GREATEREQUAL, JavaKeYLexer.GREATER_CONTD ->
                binaryLDTSpecificTerm(ctx, rightCtx, "geq", left, right);
            case JavaKeYLexer.PLUS -> binaryLDTSpecificTerm(ctx, rightCtx, IntegerLDT.ADD_STRING,
                left, right);
            case JavaKeYLexer.MINUS -> binaryLDTSpecificTerm(ctx, rightCtx, IntegerLDT.SUB_STRING,
                left, right);
            case JavaKeYLexer.UTF_UNION ->
                binaryLDTSpecificTerm(ctx, rightCtx, LocSetLDT.UNION_STRING, left, right);
            case JavaKeYLexer.UTF_INTERSECT ->
                binaryLDTSpecificTerm(ctx, rightCtx, LocSetLDT.INTERSECT_STRING, left, right);
            case JavaKeYLexer.UTF_SETMINUS ->
                binaryLDTSpecificTerm(ctx, rightCtx, LocSetLDT.SETMINUS_STRING, left, right);
            case JavaKeYLexer.STAR ->
                binaryLDTSpecificTerm(ctx, rightCtx, IntegerLDT.MUL_STRING, left, right);
            case JavaKeYLexer.SLASH ->
                binaryLDTSpecificTerm(ctx, rightCtx, "div", left, right);
            case JavaKeYLexer.PERCENT ->
                binaryLDTSpecificTerm(ctx, rightCtx, "mod", left, right);
            case JavaKeYLexer.UTF_PRECEDES -> binaryTerm(ctx, rightCtx,
                services.getTypeConverter().getHeapLDT().getPrec(), left, right);
            case JavaKeYLexer.UTF_SUBSET_EQ, JavaKeYLexer.UTF_SUBSEQ ->
                binaryLDTSpecificTerm(ctx, rightCtx, "le", left, right);
            case JavaKeYLexer.UTF_IN -> binaryTerm(ctx, rightCtx,
                services.getTypeConverter().getLocSetLDT().getElementOf(), left, right);
            case JavaKeYLexer.ASSIGN -> capsulateTf(ctx,
                () -> getServices().getTermBuilder().elementary(left, right));
            case JavaKeYLexer.PARALLEL ->
                binaryTerm(ctx, UpdateJunctor.PARALLEL_UPDATE, left, right);
            default -> throw new IllegalStateException(
                "Unsupported binary operator: " + node.getOperatorType());
        };
    }

    private Operator lookupMixFixOperator(ParserRuleContext ctx, String name) {
        if ("skip".equals(name)) {
            return UpdateJunctor.SKIP;
        }
        return lookupVarfuncId(ctx, name, null);
    }

    private static ParserRuleContext syntheticContext(List<Token> tokens, MixFixAst node) {
        return syntheticContext(tokens, node.getStart(), node.getEnd());
    }

    private static ParserRuleContext syntheticContext(List<Token> tokens, int startIndex,
            int endIndex) {
        return new SyntheticContext(tokens, startIndex, endIndex);
    }

    private static final class SyntheticContext extends ParserRuleContext {
        private final List<Token> tokens;
        private final int startIndex;
        private final int endIndex;

        SyntheticContext(List<Token> tokens, int startIndex, int endIndex) {
            this.tokens = tokens;
            this.endIndex = Math.min(endIndex, tokens.size());
            this.startIndex = Math.min(startIndex, Math.max(0, this.endIndex - 1));
            this.start = tokens.get(this.startIndex);
            this.stop = tokens.get(Math.max(this.startIndex, this.endIndex - 1));
        }

        @Override
        public String getText() {
            return tokenRangeText(tokens, startIndex, endIndex);
        }
    }

    private static String tokenRangeText(List<Token> tokens, int start, int end) {
        StringBuilder sb = new StringBuilder();
        for (int i = start; i < end; i++) {
            sb.append(tokens.get(i).getText());
        }
        return sb.toString();
    }

    @Override
    public JTerm visitElementary_update_term(JavaKeYParser.Elementary_update_termContext ctx) {
        JTerm a = accept(ctx.a);
        JTerm b = accept(ctx.b);
        if (b != null) {
            return updateOrigin(getServices().getTermBuilder().elementary(a, b), ctx, services);
        }
        return updateOrigin(a, ctx, services);
    }

    @Override
    public JTerm visitEquivalence_term(JavaKeYParser.Equivalence_termContext ctx) {
        JTerm a = accept(ctx.a);
        if (ctx.b.isEmpty()) {
            return a;
        }

        JTerm cur = a;
        for (JavaKeYParser.Implication_termContext context : ctx.b) {
            JTerm b = accept(context);
            cur = binaryTerm(ctx, Equality.EQV, cur, b);

        }
        return cur;
    }

    private JTerm binaryTerm(ParserRuleContext ctx, Operator operator,
            JTerm left, JTerm right) {
        return binaryTerm(ctx, ctx, operator, left, right);
    }

    /**
     * Like {@link #binaryTerm(ParserRuleContext, Operator, JTerm, JTerm)}, but reports a failure
     * (e.g. a sort mismatch) at {@code errorCtx} - typically the operand that does not fit - while
     * still attaching the origin of the whole expression {@code ctx}.
     */
    private JTerm binaryTerm(ParserRuleContext ctx, ParserRuleContext errorCtx, Operator operator,
            JTerm left, JTerm right) {
        if (right == null) {
            return updateOrigin(left, ctx, services);
        }
        return capsulateTf(ctx, errorCtx,
            () -> updateOrigin(getTermFactory().createTerm(operator, left, right), ctx,
                services));
    }

    @Override
    public JTerm visitImplication_term(JavaKeYParser.Implication_termContext ctx) {
        JTerm termL = accept(ctx.a);
        JTerm termR = accept(ctx.b);
        return binaryTerm(ctx, Junctor.IMP, termL, termR);
    }

    @Override
    public JTerm visitDisjunction_term(JavaKeYParser.Disjunction_termContext ctx) {
        JTerm t = accept(ctx.a);
        for (JavaKeYParser.Conjunction_termContext c : ctx.b) {
            t = binaryTerm(ctx, Junctor.OR, t, accept(c));
        }
        return t;
    }

    @Override
    public JTerm visitConjunction_term(JavaKeYParser.Conjunction_termContext ctx) {
        JTerm t = accept(ctx.a);
        for (JavaKeYParser.Term60Context c : ctx.b) {
            t = binaryTerm(ctx, Junctor.AND, t, accept(c));
        }
        return t;
        // Term termR = accept(ctx.b);
        // return binaryTerm(ctx, Junctor.AND, termL, termR);
    }

    @Override
    public Object visitUnary_minus_term(JavaKeYParser.Unary_minus_termContext ctx) {
        JTerm result = accept(ctx.sub);
        assert result != null;
        if (ctx.MINUS() != null) {
            return applyUnaryMinus(result, ctx);
        }
        return result;
    }

    private JTerm applyUnaryMinus(JTerm result, ParserRuleContext ctx) {
        Function Z = functions().lookup(IntegerLDT.NUMBERS_NAME);
        final Function realNumbers = functions().lookup(RealLDT.REAL_NUMBERS_NAME);
        if (result.op() == Z) {
            // weigl: rewrite neg(Z(1(#)) to Z(neglit(1(#))
            // This mimics the old JavaKeYParser behaviour. Unknown if necessary.
            final Function neglit = functions().lookup("neglit");
            final JTerm num = result.sub(0);
            return capsulateTf(ctx,
                () -> getTermFactory().createTerm(Z, getTermFactory().createTerm(neglit, num)));
        } else if (realNumbers != null && result.op() == realNumbers) {
            final Function neglit = functions().lookup("neglit");
            final JTerm unscaled = result.sub(0);
            final JTerm scale = result.sub(1);
            return capsulateTf(ctx, () -> getTermFactory().createTerm(realNumbers,
                getTermFactory().createTerm(neglit, unscaled), scale));
        } else if (result.sort() != JavaDLTheory.FORMULA) {
            Sort sort = result.sort();
            if (sort == null) {
                semanticError(ctx, "No sort for %s", result);
            }
            LDT ldt = services.getTypeConverter().getLDTFor(sort);
            if (ldt == null) {
                // falling back to integer ldt (for instance for untyped schema variables)
                ldt = services.getTypeConverter().getIntegerLDT();
            }
            Function op = ldt.getFunctionFor("neg", services);
            if (op == null) {
                semanticError(ctx, "Could not find function symbol 'neg' for sort '%s'.", sort);
            }
            return capsulateTf(ctx, () -> getTermFactory().createTerm(op, result));
        } else {
            semanticError(ctx, "Formulas cannot be prefixed with '-'");
            return result;
        }
    }

    @Override
    public JTerm visitNegation_term(JavaKeYParser.Negation_termContext ctx) {
        JTerm termL = accept(ctx.sub);
        if (ctx.NOT() != null) {
            return capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.NOT, termL));
        } else {
            return termL;
        }
    }

    @Override
    public JTerm visitEquality_term(JavaKeYParser.Equality_termContext ctx) {
        JTerm termL = accept(ctx.a);
        JTerm termR = accept(ctx.b);
        JTerm eq = binaryTerm(ctx, Equality.EQUALS, termL, termR);
        if (ctx.NOT_EQUALS() != null) {
            return capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.NOT, eq));
        }
        return eq;
    }

    @Override
    public Object visitComparison_term(JavaKeYParser.Comparison_termContext ctx) {
        JTerm termL = accept(ctx.a);
        JTerm termR = accept(ctx.b);

        if (termR == null) {
            return updateOrigin(termL, ctx, services);
        }

        String op_name = "";
        if (ctx.LESS() != null) {
            op_name = "lt";
        }
        if (ctx.LESSEQUAL() != null) {
            op_name = "leq";
        }
        if (ctx.GREATER() != null) {
            op_name = "gt";
        }
        if (ctx.GREATEREQUAL() != null || ctx.GREATER_CONTD() != null) {
            op_name = "geq";
        }
        return binaryLDTSpecificTerm(ctx, ctx.b, op_name, termL, termR);

    }

    @Override
    public Object visitWeak_arith_term(JavaKeYParser.Weak_arith_termContext ctx) {
        JTerm termL = Objects.requireNonNull(accept(ctx.a));
        if (ctx.op.isEmpty()) {
            return updateOrigin(termL, ctx, services);
        }

        List<JTerm> terms = mapOf(ctx.b);
        JTerm last = termL;
        for (int i = 0; i < terms.size(); i++) {
            String opname = "";
            switch (ctx.op.get(i).getType()) {
                case JavaKeYLexer.UTF_INTERSECT -> opname = LocSetLDT.INTERSECT_STRING;
                case JavaKeYLexer.UTF_SETMINUS -> opname = LocSetLDT.SETMINUS_STRING;
                case JavaKeYLexer.UTF_UNION -> opname = LocSetLDT.UNION_STRING;
                case JavaKeYLexer.PLUS -> opname = IntegerLDT.ADD_STRING;
                case JavaKeYLexer.MINUS -> opname = IntegerLDT.SUB_STRING;
                default -> semanticError(ctx, "Unexpected token: %s", ctx.op.get(i));
            }
            JTerm cur = terms.get(i);
            last = binaryLDTSpecificTerm(ctx, ctx.b.get(i), opname, last, cur);
        }
        return last;
    }

    private JTerm binaryLDTSpecificTerm(ParserRuleContext ctx, ParserRuleContext errorCtx,
            String opname, JTerm last, JTerm cur) {
        Sort sort = last.sort();
        if (sort == null) {
            semanticError(ctx, "No sort for %s", last);
        }
        LDT ldt = services.getTypeConverter().getLDTFor(sort);
        if (ldt == null) {
            // falling back to integer ldt (for instance for untyped schema variables)
            ldt = services.getTypeConverter().getIntegerLDT();
        }
        Function op = ldt.getFunctionFor(opname, services);
        if (op == null) {
            semanticError(ctx, "Could not find function symbol '%s' for sort '%s'.", opname, sort);
        }
        // point a sort mismatch at the operand (errorCtx), not the whole expression
        return binaryTerm(ctx, errorCtx, op, last, cur);
    }


    @Override
    public Object visitStrong_arith_term_1(JavaKeYParser.Strong_arith_term_1Context ctx) {
        JTerm termL = accept(ctx.a);
        if (ctx.b.isEmpty()) {
            return updateOrigin(termL, ctx, services);
        }
        List<JTerm> terms = mapOf(ctx.b);
        JTerm last = termL;
        for (int i = 0; i < terms.size(); i++) {
            last = binaryLDTSpecificTerm(ctx, ctx.b.get(i), IntegerLDT.MUL_STRING, last,
                terms.get(i));
        }
        return last;
    }

    @Override
    public Object visitEmptyset(JavaKeYParser.EmptysetContext ctx) {
        var op = services.getTypeConverter().getLocSetLDT().getEmpty();
        return updateOrigin(getTermFactory().createTerm(op), ctx, services);
    }

    @Override
    public Object visitStrong_arith_term_2(JavaKeYParser.Strong_arith_term_2Context ctx) {
        if (ctx.b.isEmpty()) { // fast path
            return accept(ctx.a);
        }

        List<JTerm> termL = mapOf(ctx.b);
        // List<String> opName = ctx.op.stream().map(it -> it.getType()== JavaKeYLexer.PERCENT ?
        // "mod" :
        // "div").collect(Collectors.toList());

        JTerm term = accept(ctx.a);
        var sort = term.sort();
        if (sort == null) {
            semanticError(ctx, "No sort for term '%s'", term);
        }

        var ldt = services.getTypeConverter().getLDTFor(sort);

        if (ldt == null) {
            // falling back to integer ldt (for instance for untyped schema variables)
            ldt = services.getTypeConverter().getIntegerLDT();
        }

        assert ctx.op.size() == ctx.b.size();

        for (int i = 0; i < termL.size(); i++) {
            var opName = ctx.op.get(i).getType() == JavaKeYLexer.PERCENT ? "mod" : "div";
            Function op = ldt.getFunctionFor(opName, services);
            if (op == null) {
                semanticError(ctx, "Could not find function symbol '%s' for sort '%s'.", opName,
                    sort);
            }
            term = binaryTerm(ctx, ctx.b.get(i), op, term, termL.get(i));
        }
        return term;
    }

    protected JTerm capsulateTf(ParserRuleContext ctx, Supplier<JTerm> termSupplier) {
        return capsulateTf(ctx, ctx, termSupplier);
    }

    /**
     * Builds a term and, on failure, raises a {@link BuildingException} that <em>describes</em> the
     * whole term {@code ctx} but is <em>located</em> at {@code locationCtx} (e.g. the offending
     * operand of a binary operation rather than the whole expression).
     */
    protected JTerm capsulateTf(ParserRuleContext ctx, ParserRuleContext locationCtx,
            Supplier<JTerm> termSupplier) {
        try {
            return termSupplier.get();
        } catch (TermCreationException e) {
            // Surface the actual reason (usually an arity or sort/type mismatch) instead of the
            // generic "Could not build term". The TermCreationException message lists the expected
            // and actual argument sorts, including the sort hashes - these are kept on purpose:
            // they let one distinguish two different sort objects that share the same name.
            String reason = e.getMessage() == null ? "" : "\n" + e.getMessage();
            String msg = String.format("Could not type-check term '%s'.%s", ctx.getText(), reason);
            Token at = locationCtx != null ? locationCtx.start : (ctx != null ? ctx.start : null);
            throw new BuildingException(at, null, msg, e);
        }
    }

    @Override
    public Object visitBracket_term(JavaKeYParser.Bracket_termContext ctx) {
        JTerm t = accept(ctx.primitive_labeled_term());
        for (int i = 0; i < ctx.bracket_suffix_heap().size(); i++) {
            JavaKeYParser.Brace_suffixContext brace_suffix =
                ctx.bracket_suffix_heap(i).brace_suffix();
            ParserRuleContext heap = ctx.bracket_suffix_heap(i).heap;
            t = accept(brace_suffix, t);
            if (heap != null) {
                t = replaceHeap(t, accept(heap), heap);
            }
        }
        if (ctx.attribute().isEmpty()) {
            return t;
        }
        return handleAttributes(t, ctx.attribute());
    }

    /*
     * @Override public String
     * visitStaticAttributeOrQueryReference(JavaKeYParser.StaticAttributeOrQueryReferenceContext
     * ctx) {
     * //TODO weigl: this rule is a total grammar blower. String attrReference = ctx.id.getText();
     * for (int i = 0; i < ctx.EMPTYBRACKETS().size(); i++) { attrReference += "[]"; }
     *
     * /*KeYJavaType kjt = null; kjt = getTypeByClassName(attrReference); if (kjt == null) {
     * throwEx(new NotDeclException(input, "Class", attrReference)); } attrReference =
     * kjt.getSort().name().toString(); match(input, DOT, null); attrReference += "::" +
     * input.LT(1).getText(); match(input, IDENT, null); if(savedGuessing > -1) { state.backtracking
     * = savedGuessing; savedGuessing = -1; }
     */
    // return attrReference;
    // }

    /*
     * @Override public Term
     * visitStatic_attribute_suffix(JavaKeYParser.Static_attribute_suffixContext
     * ctx) { Operator v = null; String attributeName =
     * accept(ctx.staticAttributeOrQueryReference()); String className; if
     * (attributeName.indexOf(':') != -1) { className = attributeName.substring(0,
     * attributeName.indexOf(':')); } else { className = attributeName.substring(0,
     * attributeName.lastIndexOf(".")); } v =
     * getAttributeInPrefixSort(getTypeByClassName(className).getSort(), attributeName); return
     * createAttributeTerm(null, v, ctx); }
     */

    private LogicVariable bindVar(String id, Sort s) {
        LogicVariable v = new LogicVariable(new Name(id), s);
        namespaces().setVariables(variables().extended(v));
        return v;
    }

    private LogicVariable bindVar(LogicVariable v) {
        namespaces().setVariables(variables().extended(v));
        return v;
    }

    private void bindVar() {
        namespaces().setVariables(new Namespace<>(variables()));
    }

    private JTerm toZNotation(String literal, Namespace<Function> functions) {
        literal = literal.replace("_", "");
        final boolean negative = (literal.charAt(0) == '-');
        if (negative) {
            literal = literal.substring(1);
        }
        int base = 10;

        if (literal.startsWith("0x")) {
            literal = literal.substring(2);
            base = 16;
        }

        if (literal.startsWith("0b")) {
            literal = literal.substring(2);
            base = 8;
        }

        BigInteger bi = new BigInteger(literal, base);
        return toZNotation(bi, functions);
    }

    private JTerm toZNotation(BigInteger bi, Namespace<Function> functions) {
        boolean negative = bi.signum() < 0;
        String s = bi.abs().toString();
        JTerm result = getTermFactory().createTerm(functions.lookup(new Name("#")));

        for (int i = 0; i < s.length(); i++) {
            result = getTermFactory().createTerm(
                functions.lookup(new Name(s.substring(i, i + 1))),
                result);
        }

        if (negative) {
            result = getTermFactory().createTerm(functions.lookup(new Name("neglit")),
                result);
        }
        return getTermFactory().createTerm(functions.lookup(new Name("Z")), result);
    }

    @Override
    public Sequent visitSeq(JavaKeYParser.SeqContext ctx) {
        ImmutableList<SequentFormula> ant = accept(ctx.ant);
        ImmutableList<SequentFormula> suc = accept(ctx.suc);
        return JavaDLSequentKit.createSequent(ant, suc);
    }

    @Override
    public Sequent visitSeqEOF(JavaKeYParser.SeqEOFContext ctx) {
        return accept(ctx.seq());
    }

    @Override
    public Object visitTermorseq(JavaKeYParser.TermorseqContext ctx) {
        JTerm head = accept(ctx.head);
        Sequent s = accept(ctx.s);
        ImmutableList<SequentFormula> ss = accept(ctx.ss);
        if (head != null && s == null && ss == null) {
            return head;
        }
        if (head != null && ss != null) {
            // A sequent with only head in the antecedent.
            var ant = ImmutableList.singleton(new SequentFormula(head));
            return JavaDLSequentKit.createSequent(ant, ss);
        }
        if (head != null && s != null) {
            // A sequent. Prepend head to the antecedent.
            var newAnt = s.antecedent().insertFirst(new SequentFormula(head)).getFormulaList();
            return JavaDLSequentKit.createSequent(newAnt, s.succedent().asList());
        }
        if (ss != null) {
            return JavaDLSequentKit.createSequent(ImmutableList.nil(), ss);
        }
        assert (false);
        return null;
    }

    @Override
    public ImmutableList<SequentFormula> visitSemisequent(JavaKeYParser.SemisequentContext ctx) {
        ImmutableList<SequentFormula> ss = accept(ctx.ss);
        if (ss == null) {
            ss = ImmutableList.nil();
        }
        JTerm head = accept(ctx.term());
        if (head != null) {
            ss = ss.prepend(new SequentFormula(head));
        }
        return ss;
    }

    protected void enableJavaSchemaMode() {
        javaSchemaModeAllowed = true;
    }

    protected void disableJavaSchemaMode() {
        javaSchemaModeAllowed = false;
    }

    private PairOfStringAndJavaBlock getJavaBlock(Token t) {
        PairOfStringAndJavaBlock sjb = new PairOfStringAndJavaBlock();
        String s = t.getText().trim();
        String cleanJava = trimJavaBlock(s);
        sjb.opName = operatorOfJavaBlock(s);

        var jr = services.getJavaService();
        var schema = javaSchemaModeAllowed ? schemaVariables() : null;
        try {
            sjb.javaBlock =
                jr.readBlockWithProgramVariables(programVariables(), cleanJava, schemaVariables());
        } catch (Exception e) {
            try {
                // Retry with an empty context: the first attempt may have failed only
                // because the surrounding program variables were not needed/visible.
                sjb.javaBlock = jr.readBlockWithEmptyContext(cleanJava, schema);
            } catch (Exception e1) {
                // If the real reason is that the Java model itself could not be built - e.g. a
                // boot/library stub under JavaRedux does not parse, or a \bootclasspath/\classpath
                // entry is missing - then this modality's Java block is an innocent bystander: it
                // merely happens to be the first place that needs the (now unavailable) Java types.
                // Blaming it with "Could not parse Java block ..." is misleading. Surface the
                // underlying environment-setup failure directly.
                RuntimeException environmentFailure = findEnvironmentSetupFailure(e);
                if (environmentFailure != null) {
                    throw environmentFailure;
                }
                // Both attempts failed. Report the failure from the first attempt
                // (the one with the surrounding program variables in scope); it
                // usually carries the most meaningful reason. Crucially, embed that
                // reason into the message and attach a location so that the actual
                // cause is no longer hidden behind a generic "Could not parse java"
                // message (see ExceptionTools#getMessage). The inner exception
                // reports a position relative to the Java block; map it back to the
                // absolute position in the .key file so that the error points at the
                // offending Java code rather than at the modality token.
                Position pos = mapBlockPositionToFile(t, cleanJava, e);
                // Report the underlying reason(s) directly, without the bundling exception's
                // "Error occurred: <memory:/>:..." header noise.
                String reason = ExceptionTools.getMessages(e).stream()
                        .map(de.uka.ilkd.key.speclang.PositionedString::getText)
                        .collect(Collectors.joining("\n"));
                reason = JavaService.humanizeJavaParserJargon(reason);
                throw new BuildingException(t, pos,
                    "Could not parse Java block '" + cleanJava + "':\n" + reason,
                    e);
            }
        }
        return sjb;
    }

    /**
     * Walks the cause chain of {@code t} looking for a failure that is really about building the
     * Java model (setting up the environment), not about the modality's in-memory Java block. Such
     * a failure means the whole model could not be built, so it - not the modality that first
     * triggered the model build - is the true cause. Two kinds are recognised:
     * <ul>
     * <li>a {@link BuildingExceptions} whose issues all point at an actual source file on disk (a
     * {@code .java}/{@code .jml} stub that does not parse); it already carries file and position,
     * so
     * it is surfaced as-is;</li>
     * <li>an {@link IOException} (a missing {@code \bootclasspath}/{@code \classpath} directory, or
     * another IO problem while reading the model); it is wrapped so its concrete message is shown
     * without the "Could not parse Java block" noise.</li>
     * </ul>
     *
     * @param t the exception caught while reading a Java block
     * @return the exception to surface instead, or {@code null} if the failure is genuinely about
     *         the Java block itself
     */
    private static @Nullable RuntimeException findEnvironmentSetupFailure(@Nullable Throwable t) {
        for (Throwable c = t; c != null; c = c.getCause()) {
            if (c instanceof BuildingExceptions be && !be.getErrors().isEmpty()
                    && be.getErrors().stream().allMatch(ExpressionBuilder::pointsAtSourceFile)) {
                return be;
            }
            if (c instanceof IOException) {
                return new BuildingException(c);
            }
        }
        return null;
    }

    /**
     * @return whether the issue points at a real source file on disk (as opposed to an in-memory
     *         fragment such as {@code <string>} or {@code memory:/...} used for modality blocks).
     */
    private static boolean pointsAtSourceFile(BuildingIssue issue) {
        String src = issue.sourceName();
        return src != null && (src.endsWith(".java") || src.endsWith(".jml"));
    }

    /**
     * Maps a position reported relative to a Java block back to the absolute position in the
     * surrounding .key file. The Java block is contained in a single modality token {@code t};
     * the inner exception {@code inner} reports a position relative to the cleaned Java code.
     *
     * @param t the modality token containing the Java block
     * @param cleanJava the Java code (without modality markers) as handed to the Java parser
     * @param inner the exception thrown while parsing the Java block
     * @return the absolute position in the .key file, or {@code null} if it cannot be determined
     *         (in which case the caller falls back to the token position)
     */
    private static @Nullable Position mapBlockPositionToFile(Token t, String cleanJava,
            Throwable inner) {
        Position blockPos = blockRelativePosition(inner, cleanJava);
        if (blockPos == null) {
            return null;
        }

        String raw = t.getText();
        int idx = raw.indexOf(cleanJava);
        if (idx < 0) {
            return null;
        }
        // Walk from the start of the token to the start of the Java code, tracking the position.
        int line = t.getLine(); // 1-based
        int col = t.getCharPositionInLine() + 1; // 1-based
        for (int i = 0; i < idx; i++) {
            if (raw.charAt(i) == '\n') {
                line++;
                col = 1;
            } else {
                col++;
            }
        }
        // Add the block-relative position (1-based line/column inside cleanJava).
        if (blockPos.line() == 1) {
            return Position.newOneBased(line, col + (blockPos.column() - 1));
        }
        return Position.newOneBased(line + (blockPos.line() - 1), blockPos.column());
    }

    /**
     * Determines the position of an error <em>relative to the Java block</em> {@code cleanJava}
     * (1-based line/column). It first asks the exception for a location; if there is none (e.g. an
     * unresolved-type error from the symbol solver, which carries no source range), it falls back
     * to locating the offending identifier name in the block so the error can still point at it.
     */
    private static @Nullable Position blockRelativePosition(Throwable inner, String cleanJava) {
        try {
            var loc = ExceptionTools.getLocation(inner);
            if (loc != null && !loc.getPosition().isNegative()) {
                return loc.getPosition();
            }
        } catch (Exception ignore) {
            // fall through to the symbol-name heuristic
        }
        String symbol = unresolvedSymbolName(inner);
        if (symbol != null) {
            int idx = indexOfIdentifier(cleanJava, symbol);
            if (idx >= 0) {
                int line = 1;
                int col = 1;
                for (int i = 0; i < idx; i++) {
                    if (cleanJava.charAt(i) == '\n') {
                        line++;
                        col = 1;
                    } else {
                        col++;
                    }
                }
                return Position.newOneBased(line, col);
            }
        }
        return null;
    }

    /**
     * Extracts the offending name from an "Unsolved symbol : X" message, or null.
     * <p>
     * Version-sensitive: this matches the JavaParser symbol solver's message format. If that ever
     * changes, the match simply fails and we return null, so the caller falls back to the modality
     * token position - no functionality is lost.
     */
    private static @Nullable String unresolvedSymbolName(Throwable inner) {
        var m = java.util.regex.Pattern.compile("Unsolved symbol\\s*:\\s*([A-Za-z_$][\\w$.]*)")
                .matcher(ExceptionTools.getMessage(inner));
        return m.find() ? m.group(1) : null;
    }

    /** Index of {@code name} in {@code s} as a whole identifier (not a substring), or -1. */
    private static int indexOfIdentifier(String s, String name) {
        int from = 0;
        int i;
        while ((i = s.indexOf(name, from)) >= 0) {
            boolean leftOk = i == 0 || !Character.isJavaIdentifierPart(s.charAt(i - 1));
            int after = i + name.length();
            boolean rightOk =
                after >= s.length() || !Character.isJavaIdentifierPart(s.charAt(after));
            if (leftOk && rightOk) {
                return i;
            }
            from = i + 1;
        }
        return -1;
    }

    @Override
    public Object visitMetaId(JavaKeYParser.MetaIdContext ctx) {
        String id = visitSimple_ident(ctx.simple_ident());
        TermTransformer v = AbstractTermTransformer.name2metaop(id);
        if (v == null) {
            semanticError(ctx, "Unknown metaoperator: " + id);
        }
        return v;
    }

    @Override
    public JTerm visitMetaTerm(JavaKeYParser.MetaTermContext ctx) {
        Operator metaId = accept(ctx.metaId());
        List<JTerm> t = mapOf(ctx.term());
        return capsulateTf(ctx, () -> getTermFactory().createTerm(metaId, t));
    }

    public JTerm createAttributeTerm(JTerm prefix, Operator attribute, ParserRuleContext ctx) {
        JTerm result = prefix;

        if (attribute instanceof JOperatorSV sv) {
            /*
             * if (!inSchemaMode()) { semanticError(null,
             * "Schemavariables may only occur inside taclets."); }
             */
            if (sv.sort() instanceof ProgramSVSort
                    || sv.sort() == AbstractTermTransformer.METASORT) {
                semanticError(null, "Cannot use schema variable " + sv + " as an attribute");
            }
            result = getServices().getTermBuilder().select(sv.sort(),
                getServices().getTermBuilder().getBaseHeap(), prefix,
                capsulateTf(ctx, () -> getTermFactory().createTerm(attribute)));
        } else {
            if (attribute instanceof LogicVariable) {
                JTerm attrTerm = capsulateTf(ctx, () -> getTermFactory().createTerm(attribute));
                result = getServices().getTermBuilder().dot(JavaDLTheory.ANY, result, attrTerm);
            } else if (attribute instanceof ProgramConstant) {
                result = capsulateTf(ctx, () -> getTermFactory().createTerm(attribute));
            } else if (attribute == getServices().getJavaInfo().getArrayLength()) {
                JTerm finalResult = result;
                result =
                    capsulateTf(ctx, () -> getServices().getTermBuilder().dotLength(finalResult));
            } else {
                ProgramVariable pv = (ProgramVariable) attribute;
                Function fieldSymbol = getServices().getTypeConverter().getHeapLDT()
                        .getFieldSymbolForPV((LocationVariable) pv, getServices());
                if (pv.isStatic()) {
                    result = getServices().getTermBuilder().staticDot(pv.sort(), fieldSymbol);
                } else {
                    result = getServices().getTermBuilder().dot(pv.sort(), result, fieldSymbol);
                }
            }
        }
        return result;
    }

    private Operator getAttributeInPrefixSort(Sort prefixSort, String attributeName) {
        final JavaInfo javaInfo = getJavaInfo();

        Operator result = schemaVariables().lookup(new Name(attributeName));
        // if (result == null) {

        final boolean unambigousAttributeName = attributeName.indexOf(':') != -1;

        if (unambigousAttributeName) {
            result = javaInfo.getAttribute(attributeName);
        } else if (attributeName.equals("length")) {
            try {
                result = javaInfo.getArrayLength();
            } catch (Exception ex) {
                throw new BuildingException(ex);
            }
        } else {
            final KeYJavaType prefixKJT = javaInfo.getKeYJavaType(prefixSort);
            if (prefixKJT == null) {
                semanticError(null,
                    "Could not find type '" + prefixSort + "'. Maybe mispelled or "
                        + "you use an array or object type in a .key-file with missing "
                        + "\\javaSource section.");
            }

            var javaAttributeName = JavaDLFieldNames.split(attributeName).nameWithoutFieldPrefix();
            ProgramVariable var =
                javaInfo.getCanonicalFieldProgramVariable(javaAttributeName, prefixKJT);
            if (var == null) {
                LogicVariable logicalvar =
                    (LogicVariable) namespaces().variables().lookup(attributeName);
                if (logicalvar == null) {
                    semanticError(null, "There is no attribute '%s' declared in type '%s' and no "
                        + "logical variable of that name.", attributeName, prefixSort);
                } else {
                    result = logicalvar;
                }
            } else {
                result = var;
            }
        }
        // }

        if (result == null && !("length".equals(attributeName))) {
            throwEx(new NotDeclException("Attribute ", attributeName));
        }
        return result;
    }

    /*
     * @Override public String visitAttrid(JavaKeYParser.AttridContext ctx) { return ctx.getText();
     * }
     */

    private String unescapeString(String string) {
        char[] chars = string.toCharArray();
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < chars.length; i++) {
            if (chars[i] == '\\' && i < chars.length - 1) {
                switch (chars[++i]) {
                    case 'n' -> sb.append("\n");
                    case 'f' -> sb.append("\f");
                    case 'r' -> sb.append("\r");
                    case 't' -> sb.append("\t");
                    case 'b' -> sb.append("\b");
                    case ':' -> sb.append("\\:");
                    // this is so in KeY ...
                    default -> sb.append(chars[i]);
                    // this more relaxed than before, \a becomes a ...
                }
            } else {
                sb.append(chars[i]);
            }
        }
        return sb.toString();
    }

    @Override
    public JTerm visitString_literal(JavaKeYParser.String_literalContext ctx) {
        String s = unescapeString(ctx.id.getText());
        final String content = s.substring(1, s.length() - 1);
        return getServices().getTypeConverter()
                .convertToLogicElement(new StringLiteral(StringLiteral.quote(content)));
    }

    @Override
    public Object visitCast_term(JavaKeYParser.Cast_termContext ctx) {
        JTerm result = accept(ctx.sub);
        if (ctx.sortId() == null) {
            return result;
        }

        Sort s = accept(ctx.sortId());
        // Sort objectSort = getServices().getJavaInfo().objectSort();
        if (s == null) {
            semanticError(ctx, "Tried to cast to unknown type.");
        } /*
           * else if (objectSort != null && !s.extendsTrans(objectSort)
           * && result.sort().extendsTrans(objectSort)) {
           * semanticError(ctx, "Illegal cast from " + result.sort() + " to sort " + s
           * + ". Casts between primitive and reference types are not allowed. ");
           * }
           */
        assert s != null;
        ParametricFunctionInstance castSymbol =
            getServices().getJavaDLTheory().getCastSymbol(s, services);
        return getTermFactory().createTerm(castSymbol, result);
    }

    private void markHeapAsExplicit(JTerm a) {
        explicitHeap.add(a);
        a.subs().forEach(this::markHeapAsExplicit);
    }

    /*
     * private Term createStaticAttributeOrMethod(JavaQuery jq, JavaKeYParser.AccesstermContext ctx)
     * {
     * final var kjt = jq.kjt; String mn = jq.attributeNames; if (jq.maybeAttr != null) {
     * ProgramVariable maybeAttr = getJavaInfo().getAttribute(mn, kjt); if (maybeAttr != null) { var
     * op = getAttributeInPrefixSort(kjt.getSort(), mn); return createAttributeTerm(null, op, ctx);
     * } } else { var suffix = ctx.atom_suffix(ctx.atom_suffix().size() - 1); for (IProgramMethod pm
     * : getJavaInfo().getAllProgramMethods(kjt)) { if (pm != null && pm.isStatic() &&
     * pm.name().toString().equals(kjt.getFullName() + "::" + mn)) { List<Term> arguments =
     * mapOf(suffix.attribute_or_query_suffix().result.args.argument()); Term[] args =
     * arguments.toArray(new Term[0]); return getJavaInfo().getStaticProgramMethodTerm(mn, args,
     * kjt.getFullName()); } } } assert false; return null; }
     */

    @Override
    public Object visitBracket_access_heap_update(
            JavaKeYParser.Bracket_access_heap_updateContext ctx) {
        JTerm heap = pop();
        JTerm target = accept(ctx.target);
        JTerm val = accept(ctx.val);
        JTerm objectTerm = target.sub(1);
        JTerm fieldTerm = target.sub(2);
        return getServices().getTermBuilder().store(heap, objectTerm, fieldTerm, val);
    }


    @Override
    public Object visitBracket_access_heap_term(JavaKeYParser.Bracket_access_heap_termContext ctx) {
        JTerm heap = pop();

        String id = accept(ctx.simple_ident());
        List<JTerm> args = accept(ctx.args);
        Function f = functions().lookup(new Name(id));
        if (f == null) {
            semanticError(ctx, "Unknown heap constructor " + id);
        }
        JTerm[] arguments = args.toArray(new JTerm[0]);
        JTerm[] augmentedArgs = new JTerm[args.size() + 1];
        System.arraycopy(arguments, 0, augmentedArgs, 1, arguments.length);
        augmentedArgs[0] = heap;
        JTerm result = capsulateTf(ctx, () -> getTermFactory().createTerm(f, augmentedArgs));
        if (!result.sort().name().toString().equals("Heap")) {
            semanticError(ctx, id + " is not a heap constructor ");
        }
        return result;
    }

    @Override
    public Object visitBracket_access_star(JavaKeYParser.Bracket_access_starContext ctx) {
        JTerm reference = pop();
        JTerm rangeFrom = toZNotation("0", functions());
        JTerm lt = getServices().getTermBuilder().dotLength(reference);
        JTerm one = toZNotation("1", functions());
        JTerm rangeTo =
            getTermFactory().createTerm(functions().lookup(new Name("sub")), lt, one);
        // TODO construct
        return null;
    }

    @Override
    public Object visitBracket_access_indexrange(
            JavaKeYParser.Bracket_access_indexrangeContext ctx) {
        // | term LBRACKET indexTerm=term (DOTRANGE rangeTo=term)? RBRACKET
        // #bracket_access_indexrange
        JTerm term = pop();
        boolean sequenceAccess = term.sort().name().toString().equalsIgnoreCase("seq");
        // boolean heapUpdate = reference.sort().name().toString().equalsIgnoreCase("Heap");

        if (sequenceAccess) {
            if (ctx.rangeTo != null) {
                semanticError(ctx, "Range access for sequence terms not allowed");
            }
            JTerm indexTerm = accept(ctx.indexTerm);
            assert indexTerm != null;
            if (!isIntTerm(indexTerm)) {
                semanticError(ctx,
                    "Expecting term of sort %s as index of sequence %s, but found: %s",
                    IntegerLDT.NAME, term, indexTerm);
            }
            return getServices().getTermBuilder().seqGet(JavaDLTheory.ANY, term, indexTerm);
        }

        if (ctx.rangeTo != null) {
            JTerm rangeFrom = accept(ctx.indexTerm);
            JTerm rangeTo = accept(ctx.rangeTo);
            if (rangeTo != null) {
                if (quantifiedArrayGuard == null) {
                    semanticError(ctx,
                        "Quantified array expressions are only allowed in locations.");
                }
                LogicVariable indexVar =
                    new LogicVariable(new Name("i"), sorts().lookup(new Name("int")));
                JTerm indexTerm = capsulateTf(ctx, () -> getTermFactory().createTerm(indexVar));

                Function leq = functions().lookup(new Name("leq"));
                JTerm fromTerm =
                    capsulateTf(ctx, () -> getTermFactory().createTerm(leq, rangeFrom, indexTerm));
                JTerm toTerm =
                    capsulateTf(ctx, () -> getTermFactory().createTerm(leq, indexTerm, rangeTo));
                JTerm guardTerm = capsulateTf(ctx,
                    () -> getTermFactory().createTerm(Junctor.AND, fromTerm, toTerm));
                quantifiedArrayGuard = capsulateTf(ctx, () -> getTermFactory()
                        .createTerm(Junctor.AND, quantifiedArrayGuard, guardTerm));
                // TODO check quantifiedArrayGuard!
            }
        }
        JTerm indexTerm = accept(ctx.indexTerm);
        return capsulateTf(ctx, () -> getServices().getTermBuilder().dotArr(term, indexTerm));
    }

    @Override
    public Object visitBoolean_literal(JavaKeYParser.Boolean_literalContext ctx) {
        if (ctx.TRUE() != null) {
            return capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.TRUE));
        } else {
            return capsulateTf(ctx, () -> getTermFactory().createTerm(Junctor.FALSE));
        }
    }

    @Override
    public Object visitPrimitive_labeled_term(JavaKeYParser.Primitive_labeled_termContext ctx) {
        JTerm t = accept(ctx.primitive_term());
        if (ctx.LGUILLEMETS() != null) {
            ImmutableList<TermLabel> labels = accept(ctx.label());
            if (!labels.isEmpty()) {
                t = getServices().getTermBuilder().addLabel(t, labels);
            }
        }
        return updateOrigin(t, ctx, services);
    }

    @Override
    public ImmutableList<TermLabel> visitLabel(JavaKeYParser.LabelContext ctx) {
        List<TermLabel> labels = mapOf(ctx.single_label());
        return ImmutableList.fromList(labels);
    }

    @Override
    public TermLabel visitSingle_label(JavaKeYParser.Single_labelContext ctx) {
        String labelName = "";
        TermLabel left = null;
        TermLabel right = null;

        if (ctx.IDENT() != null) {
            labelName = ctx.IDENT().getText();
        }
        if (ctx.STAR() != null) {
            labelName = ctx.STAR().getText();
        }

        TermLabel label = null;
        List<String> parameters = mapOf(ctx.string_value());
        try {
            SchemaVariable var = schemaVariables().lookup(new Name(labelName));
            if (var instanceof TermLabel) {
                label = (TermLabel) var;
            }
            if (label == null) {
                label = getServices().getProfile().getTermLabelManager().parseLabel(labelName,
                    parameters, getServices());
            }
        } catch (Exception ex) {
            throw new BuildingException(ctx, ex);
        }
        return label;
    }

    @Override
    public Object visitAbbreviation(JavaKeYParser.AbbreviationContext ctx) {
        String sc = accept(ctx.name);
        JTerm a = abbrevMap.getTerm(sc);
        if (a == null) {
            throwEx(new NotDeclException("abbreviation", sc));
        }
        return a;
    }

    @Override
    public JTerm visitIfThenElseTerm(JavaKeYParser.IfThenElseTermContext ctx) {
        JTerm condF = (JTerm) ctx.condF.accept(this);
        if (condF.sort() != JavaDLTheory.FORMULA) {
            semanticError(ctx, "Condition of an \\if-then-else term has to be a formula.");
        }
        JTerm thenT = (JTerm) ctx.thenT.accept(this);
        JTerm elseT = (JTerm) ctx.elseT.accept(this);
        return capsulateTf(ctx,
            () -> getTermFactory().createTerm(IfThenElse.IF_THEN_ELSE, condF, thenT, elseT));
    }


    @Override
    public Object visitIfExThenElseTerm(JavaKeYParser.IfExThenElseTermContext ctx) {
        Namespace<QuantifiableVariable> orig = variables();
        List<QuantifiableVariable> exVars = accept(ctx.bound_variables());
        JTerm condF = accept(ctx.condF);
        if (condF.sort() != JavaDLTheory.FORMULA) {
            semanticError(ctx, "Condition of an \\ifEx-then-else term has to be a formula.");
        }

        JTerm thenT = accept(ctx.thenT);
        JTerm elseT = accept(ctx.elseT);
        ImmutableList<QuantifiableVariable> exVarsArray = ImmutableList.fromList(exVars);
        JTerm result = getTermFactory().createTerm(IfExThenElse.IF_EX_THEN_ELSE,
            new JTerm[] { condF, thenT, elseT }, exVarsArray, null);
        unbindVars(orig);
        return result;
    }

    @Override
    public JTerm visitQuantifierterm(JavaKeYParser.QuantifiertermContext ctx) {
        Operator op = null;
        Namespace<QuantifiableVariable> orig = variables();
        if (ctx.FORALL() != null) {
            op = Quantifier.ALL;
        }
        if (ctx.EXISTS() != null) {
            op = Quantifier.EX;
        }
        List<QuantifiableVariable> vs = accept(ctx.bound_variables());
        JTerm a1 = accept(ctx.sub);
        JTerm a = getTermFactory().createTerm(op, ImmutableList.ofFixedSize(a1),
            ImmutableList.ofFixedSize(vs.toArray(new QuantifiableVariable[0])), null);
        unbindVars(orig);
        return a;
    }

    @Override
    public JTerm visitLocset_term(JavaKeYParser.Locset_termContext ctx) {
        List<JTerm> terms = mapOf(ctx.location_term());
        return getServices().getTermBuilder().union(terms);
    }

    @Override
    public Object visitLocation_term(JavaKeYParser.Location_termContext ctx) {
        JTerm obj = accept(ctx.obj);
        JTerm field = accept(ctx.field);
        return getServices().getTermBuilder().singleton(obj, field);
    }

    @Override
    public Object visitSubstitution_term(JavaKeYParser.Substitution_termContext ctx) {
        SubstOp op = WarySubstOp.SUBST;
        Namespace<QuantifiableVariable> orig = variables();
        JAbstractSortedOperator v = accept(ctx.bv);
        unbindVars(orig);
        if (v instanceof LogicVariable) {
            bindVar((LogicVariable) v);
        } else {
            bindVar();
        }

        JTerm a1 = accept(ctx.replacement);
        JTerm a2 = oneOf(ctx.atom_prefix(), ctx.unary_formula());
        try {
            JTerm result =
                getServices().getTermBuilder().subst(op, (QuantifiableVariable) v, a1, a2);
            return result;
        } catch (Exception e) {
            throw new BuildingException(ctx, e);
        } finally {
            unbindVars(orig);
        }
    }

    @Override
    public Object visitUpdate_term(JavaKeYParser.Update_termContext ctx) {
        JTerm t = oneOf(ctx.atom_prefix(), ctx.unary_formula());
        if (ctx.u.isEmpty()) {
            return t;
        }
        JTerm u = accept(ctx.u);
        return getTermFactory().createTerm(UpdateApplication.UPDATE_APPLICATION, u, t);
    }

    public List<QuantifiableVariable> visitBound_variables(
            JavaKeYParser.Bound_variablesContext ctx) {
        return mapOf(ctx.one_bound_variable());
    }

    @Override
    public QuantifiableVariable visitOne_bound_variable(
            JavaKeYParser.One_bound_variableContext ctx) {
        String id = accept(ctx.simple_ident());
        Sort sort = accept(ctx.sortId());

        SchemaVariable ts = schemaVariables().lookup(new Name(id));
        if (ts != null) {
            if (!(ts instanceof VariableSV)) {
                semanticError(ctx,
                    ts + " is not allowed in a quantifier. Note, that you can't "
                        + "use the normal syntax for quantifiers of the form \"\\exists int i;\""
                        + " in taclets. You have to define the variable as a schema variable"
                        + " and use the syntax \"\\exists i;\" instead.");
            }
            bindVar();
            return (QuantifiableVariable) ts;
        }

        if (sort != null && id != null) {
            return bindVar(id, sort);
        }

        QuantifiableVariable result =
            doLookup(new Name(ctx.id.getText()), variables());

        if (result == null) {
            semanticError(ctx, "There is no schema variable or variable named " + id);
        }

        return result;
    }


    @Override
    public Object visitModality_term(JavaKeYParser.Modality_termContext ctx) {
        JTerm a1 = accept(ctx.sub);
        if (ctx.MODALITY() == null) {
            return a1;
        }

        PairOfStringAndJavaBlock sjb = getJavaBlock(ctx.MODALITY().getSymbol());
        Operator op;
        if (sjb.opName.charAt(0) == '#') {
            /*
             * if (!inSchemaMode()) { semanticError(ctx,
             * "No schema elements allowed outside taclet declarations (" + sjb.opName + ")"); }
             */
            JModality.JavaModalityKind kind =
                (JModality.JavaModalityKind) schemaVariables().lookup(new Name(sjb.opName));
            op = JModality.getModality(kind, sjb.javaBlock);
        } else {
            JModality.JavaModalityKind kind = JModality.JavaModalityKind.getKind(sjb.opName);
            op = JModality.getModality(kind, sjb.javaBlock);
        }
        if (op == null) {
            semanticError(ctx, "Unknown modal operator: " + sjb.opName);
        }

        return capsulateTf(ctx,
            () -> getTermFactory().createTerm(op, new JTerm[] { a1 }, null, null));
    }

    @Override
    public List<JTerm> visitArgument_list(JavaKeYParser.Argument_listContext ctx) {
        return mapOf(ctx.term());
    }

    @Override
    public Object visitChar_literal(JavaKeYParser.Char_literalContext ctx) {
        String s = ctx.CHAR_LITERAL().getText();
        int intVal = 0;
        if (s.length() == 3) {
            intVal = s.charAt(1);
        } else {
            try {
                intVal = Integer.parseInt(s.substring(3, s.length() - 1), 16);
            } catch (NumberFormatException ex) {
                semanticError(ctx, "'" + s + "' is not a valid character.");
            }
        }
        return getTermFactory().createTerm(functions().lookup(new Name("C")),
            toZNotation(String.valueOf(intVal), functions()).sub(0));
    }

    public boolean isClass(String p) {
        return getJavaInfo().getTypeByClassName(p) != null;
    }

    /**
     * Handles "a.name.or.something.else"
     *
     * @param ctx
     * @return a Term or an operator, depending on the referenced object.
     */
    @Override
    public Object visitFuncpred_name(JavaKeYParser.Funcpred_nameContext ctx) {
        List<String> parts = mapOf(ctx.name.simple_ident());
        String varfuncid = ctx.name.getText();

        if (ctx.INT_LITERAL() != null) {// number
            return toZNotation(ctx.INT_LITERAL().getText(), functions());
        }

        assert parts != null && varfuncid != null;

        boolean javaReference =
            parts.size() > 1 && (isPackage(parts.get(0)) || isClass(parts.get(0)));

        if (javaReference) {
            return splitJava(parts);
        }

        if ("skip".equals(varfuncid)) {
            return UpdateJunctor.SKIP;
        }

        Operator op;
        if (varfuncid.endsWith(LIMIT_SUFFIX)) {
            varfuncid = varfuncid.substring(0, varfuncid.length() - 5);
            op = lookupVarfuncId(ctx, varfuncid,
                null);
            if (ObserverFunction.class.isAssignableFrom(op.getClass())) {
                op = getServices().getSpecificationRepository()
                        .limitObs((ObserverFunction) op).first;
            } else {
                semanticError(ctx, "Cannot can be limited: " + op);
            }
        } else {
            String firstName =
                ctx.name == null ? ctx.INT_LITERAL().getText()
                        : ctx.name.simple_ident(0).getText();
            op = lookupVarfuncId(ctx, firstName,
                null);
            if (op instanceof ProgramVariable v && ctx.name.simple_ident().size() > 1) {
                List<JavaKeYParser.Simple_identContext> otherParts =
                    ctx.name.simple_ident().subList(1, ctx.name.simple_ident().size());
                JTerm tv = getServices().getTermFactory().createTerm(v);
                String memberName = otherParts.getFirst().getText();
                if (v.sort() == getServices().getTypeConverter().getSeqLDT().targetSort()) {
                    if ("length".equals(memberName)) {
                        return getServices().getTermBuilder().seqLen(tv);
                    } else {
                        semanticError(ctx, "There is no attribute '%s'for sequences (Seq), only "
                            + "'length' is supported.", memberName);
                    }
                } else if (v.sort() instanceof ParametricSortInstance psi && psi
                        .getBase() == getServices().getTypeConverter().getPSeqLDT().targetSort()) {
                    if ("length".equals(memberName)) {
                        return getServices().getTermBuilder().pseqLen(tv);
                    } else {
                        semanticError(ctx,
                            "There is no attribute '%s'for parametric sequences (PSeq), only "
                                + "'length' is supported.",
                            memberName);
                    }
                }
                memberName = StringUtil.trim(memberName, "()");
                Operator attr = getAttributeInPrefixSort(v.sort(), memberName);
                return createAttributeTerm(tv, attr, ctx);
            }
        }
        return op;
    }

    private JTerm visitAccesstermAsJava(JavaKeYParser.AccesstermContext ctx) {
        String firstName = accept(ctx.firstName);
        if (isPackage(firstName) || isClass(firstName)) {
            // consume suffix as long as it is part of a java class or package
            String javaPackage = isPackage(firstName) ? firstName : "";
            boolean startWithPackage = isPackage(firstName);
            String javaClass = isClass(firstName) ? firstName : "";

            int currentSuffix = 0;

            // region split up package and class name
            while (startWithPackage
                    && ctx.attribute(
                        currentSuffix) instanceof JavaKeYParser.Attribute_simpleContext a) {
                if (a.heap != null) {
                    break; // No heap on java package allowed
                }
                @Nullable
                Object cur = accept(a.id);
                if (isPackage(javaPackage + "." + cur)) {
                    javaPackage += "." + cur;
                    currentSuffix++;
                } else {
                    break;
                }
            }

            while (ctx
                    .attribute(currentSuffix) instanceof JavaKeYParser.Attribute_simpleContext a) {
                if (a.heap != null) {
                    break; // No heap on java Class name allowed
                }
                String cur = accept(a.id);
                String candidate = javaClass.isEmpty() ? cur : (javaClass + "." + cur);
                if (isClass(javaPackage + (javaPackage.isEmpty() ? "" : ".") + candidate)) {
                    javaClass = candidate;
                    currentSuffix++;
                } else {
                    break;
                }
            }
            // endregion

            KeYJavaType kjt =
                getTypeByClassName(javaPackage + (javaPackage.isEmpty() ? "" : ".") + javaClass);

            if (ctx.call() != null) {
                addWarning("Call of package or class");
            }

            JTerm current = null;
            for (int i = currentSuffix; i < ctx.attribute().size(); i++) {
                JavaKeYParser.AttributeContext attrib = ctx.attribute(i);
                boolean isLast = i == ctx.attribute().size() - 1;

                if (attrib instanceof JavaKeYParser.Attribute_simpleContext simpleContext) {
                    boolean isCall = simpleContext.call() != null;
                    ParserRuleContext heap = simpleContext.heap; // TODO?
                    String attributeName = accept(simpleContext.id);
                    ProgramVariable maybeAttr = getJavaInfo().getAttribute(attributeName, kjt);
                    if (maybeAttr != null) {
                        Operator op = getAttributeInPrefixSort(kjt.getSort(), attributeName);
                        current = createAttributeTerm(current, op, ctx);
                    } else {
                        IProgramMethod pm = getStaticQuery(kjt, attributeName);
                        if (pm != null) {
                            JTerm[] args = visitArguments(simpleContext.call().argument_list());
                            current = getJavaInfo().getStaticProgramMethodTerm(attributeName, args,
                                kjt.getFullName());
                        } else {
                            semanticError(ctx, "Unknown java attribute: %s", attributeName);
                        }
                        // TODO If not last attribute:
                        addWarning("");
                        return current;
                    }
                } else if (attrib instanceof JavaKeYParser.Attribute_complexContext attrid) {
                    String className = attrid.sort.getText();
                    String attributeName = attrid.id.getText();
                    JTerm[] args = visitArguments(attrid.call().argument_list());
                    current = getServices().getJavaInfo().getStaticProgramMethodTerm(attributeName,
                        args, className);
                    if (current == null) {
                        final Sort sort = lookupSort(className);
                        if (sort == null) {
                            semanticError(ctx, "Could not find matching sort for " + className);
                        }
                        kjt = getServices().getJavaInfo().getKeYJavaType(sort);
                        if (kjt == null) {
                            semanticError(ctx, "Found logic sort for " + className
                                + " but no corresponding java type!");
                        }
                    }
                    return current;
                } else if (attrib instanceof JavaKeYParser.Attribute_starContext) {
                    // TODO
                }
            }
            return current;
        }
        return null;
    }

    @Override
    public Object visitTermParen(JavaKeYParser.TermParenContext ctx) {
        JTerm base = accept(ctx.term());
        if (ctx.attribute().isEmpty()) {
            return base;
        }
        return handleAttributes(base, ctx.attribute());
    }

    private JTerm handleAttributes(JTerm current, List<JavaKeYParser.AttributeContext> attribute) {
        for (int i = 0; i < attribute.size(); i++) {
            JavaKeYParser.AttributeContext ctxSuffix = attribute.get(i);
            boolean isLast = i == attribute.size() - 1;

            if (ctxSuffix instanceof JavaKeYParser.Attribute_starContext) {
                current = services.getTermBuilder().allFields(current);
                if (!isLast) {
                    addWarning("");
                }
                return current;
            } else if (ctxSuffix instanceof JavaKeYParser.Attribute_simpleContext attrid) {
                String memberName = attrid.id.getText();
                Sort seqSort = lookupSort("Seq");
                if (current.sort() == seqSort) {
                    if ("length".equals(memberName)) {
                        return getServices().getTermBuilder().seqLen(current);
                    } else {
                        semanticError(ctxSuffix, "There is no attribute '%s'for sequences (Seq), "
                            + "only 'length' is supported.", memberName);
                    }
                } else if (current.sort() instanceof ParametricSortInstance psi
                        && psi.getBase() == services.getTypeConverter().getPSeqLDT().targetSort()) {
                    if ("length".equals(memberName)) {
                        return getServices().getTermBuilder().pseqLen(current);
                    } else {
                        semanticError(ctxSuffix,
                            "There is no attribute '%s'for parametric sequences (PSeq), "
                                + "only 'length' is supported.",
                            memberName);
                    }
                } else {
                    boolean isCall = attrid.call() != null;
                    JTerm[] sfxargs = isCall ? visitArguments(attrid.call().argument_list()) : null;
                    JTerm heap = accept(attrid.heap);
                    if (isCall) {
                        String classRef = current.sort().name().toString();
                        KeYJavaType kjt = getTypeByClassName(classRef); // Why not direct use of
                        // Sort?
                        if (kjt == null) {
                            semanticError(ctxSuffix, "Could not find sort for %s", classRef);
                        }
                        assert kjt != null;
                        classRef = kjt.getFullName();
                        current = getServices().getJavaInfo().getProgramMethodTerm(current,
                            memberName, sfxargs, classRef, true);
                    } else {
                        Operator attr = getAttributeInPrefixSort(current.sort(), memberName);
                        current = createAttributeTerm(current, attr, ctxSuffix);
                    }

                    if (heap != null) {
                        current = replaceHeap(current, heap, ctxSuffix);
                    }
                }
            } else if (ctxSuffix instanceof JavaKeYParser.Attribute_complexContext attrid) {
                JTerm heap = accept(attrid.heap);
                String classRef = attrid.sort.getText();
                String memberName = attrid.id.getText();
                boolean isCall = attrid.call() != null;
                JTerm[] sfxargs = isCall ? visitArguments(attrid.call().argument_list()) : null;
                if (isCall) {
                    KeYJavaType kjt = getTypeByClassName(classRef); // Why not direct use of Sort?
                    if (kjt == null) {
                        semanticError(ctxSuffix, "Could not find sort for %s", classRef);
                    }
                    assert kjt != null;
                    classRef = kjt.getFullName();
                    current = getServices().getJavaInfo().getProgramMethodTerm(current, memberName,
                        sfxargs, classRef, false);
                } else {
                    Operator op = getAttributeInPrefixSort(getTypeByClassName(classRef).getSort(),
                        classRef + JavaDLFieldNames.SEPARATOR + memberName);
                    current = createAttributeTerm(current, op, ctxSuffix);
                }

                if (current == null) {
                    final Sort sort = lookupSort(classRef);
                    if (sort == null) {
                        semanticError(ctxSuffix, "Could not find matching sort for %s", classRef);
                    }
                    KeYJavaType kjt = getServices().getJavaInfo().getKeYJavaType(sort);
                    if (kjt == null) {
                        semanticError(ctxSuffix,
                            "Found logic sort for %s but no corresponding java type!", classRef);
                    }
                }
                if (heap != null) {
                    current = replaceHeap(current, heap, ctxSuffix);
                }
            }
        }
        return current;
    }

    public <T> T defaultOnException(T defaultValue, Supplier<T> supplier) {
        try {
            return supplier.get();
        } catch (Exception e) {
            return defaultValue;
        }
    }

    @Override
    public JTerm visitAccessterm(JavaKeYParser.AccesstermContext ctx) {
        JTerm t = visitAccesstermAsJava(ctx);
        if (t != null) {
            return t;
        }

        // weigl: I am unsure if this is wise.
        String sortId = defaultOnException(null, () -> accept(ctx.simple_ident_dots()));
        String firstName = accept(ctx.simple_ident());

        ImmutableList<QuantifiableVariable> boundVars = null;
        Namespace<QuantifiableVariable> orig = null;
        JavaKeYParser.Formal_sort_argsContext genericArgsCtxt = null;
        if (ctx.formal_sort_args() != null) {
            genericArgsCtxt = ctx.formal_sort_args();
        }
        JTerm[] args = null;
        if (ctx.call() != null) {
            orig = variables();
            List<QuantifiableVariable> bv = accept(ctx.call().boundVars);
            boundVars =
                bv != null ? ImmutableList.ofFixedSize(bv.toArray(new QuantifiableVariable[0]))
                        : null;
            args = visitArguments(ctx.call().argument_list());
            if (boundVars != null) {
                unbindVars(orig);
            }
        }

        assert firstName != null;
        Operator op;

        if ("skip".equals(firstName)) {
            op = UpdateJunctor.SKIP;
        } else if (firstName.endsWith(LIMIT_SUFFIX)) {
            firstName = firstName.substring(0, firstName.length() - 5);
            op = lookupVarfuncId(ctx, sortId + "::" + firstName, null);
            if (ObserverFunction.class.isAssignableFrom(op.getClass())) {
                op = getServices().getSpecificationRepository()
                        .limitObs((ObserverFunction) op).first;
            } else {
                semanticError(ctx, "Cannot can be limited: " + op);
            }
        } else {
            if (ctx.simple_ident_dots() != null) {
                firstName = ctx.simple_ident_dots().getText() + "::" + firstName;
            }
            op = lookupVarfuncId(ctx, firstName,
                genericArgsCtxt);
        }

        JTerm current;
        Operator finalOp = op;
        if (op instanceof ParsableVariable) {
            if (args != null) {
                semanticError(ctx, "You used the variable `%s` like a predicate or function.", op);
            }
            if (boundVars != null) {
                addWarning(ctx, "Bounded variable are ignored on a variable");
            }
            current = termForParsedVariable((ParsableVariable) op, ctx);
        } else {
            if (boundVars == null) {
                JTerm[] finalArgs = args;
                current = capsulateTf(ctx, () -> getTermFactory().createTerm(finalOp, finalArgs));
            } else {
                // sanity check
                assert op instanceof Function;
                for (int i = 0; i < args.length; i++) {
                    if (i < op.arity() && !op.bindVarsAt(i)) {
                        for (QuantifiableVariable qv : args[i].freeVars()) {
                            if (boundVars.contains(qv)) {
                                semanticError(ctx,
                                    "Building function term " + op
                                        + " with bound variables failed: " + "Variable " + qv
                                        + " must not occur free in subterm " + args[i]);
                            }
                        }
                    }
                }
                ImmutableList<QuantifiableVariable> finalBoundVars = boundVars;
                // create term
                JTerm[] finalArgs1 = args;
                current = capsulateTf(ctx,
                    () -> getTermFactory().createTerm(finalOp, finalArgs1, finalBoundVars, null));
            }
        }
        current = handleAttributes(current, ctx.attribute());
        return current;
    }

    private @Nullable JTerm[] visitArguments(JavaKeYParser.@Nullable Argument_listContext call) {
        List<JTerm> arguments = accept(call);
        return arguments == null ? null : arguments.toArray(new JTerm[0]);
    }

    @Override
    public Object visitFloatLiteral(FloatLiteralContext ctx) {
        String txt = ctx.getText(); // full text of node incl. unary minus.
        return toFPNotation(txt);
    }

    @Override
    public Object visitDoubleLiteral(DoubleLiteralContext ctx) {
        String txt = ctx.getText(); // full text of node incl. unary minus.
        return toDFPNotation(txt.substring(0, txt.length() - 1));
    }

    @Override
    public Object visitRealLiteral(RealLiteralContext ctx) {
        // full text incl. an optional leading '-' and the optional 'r'/'R' suffix
        String txt = ctx.getText();
        final char last = txt.charAt(txt.length() - 1);
        if (last == 'r' || last == 'R') {
            txt = txt.substring(0, txt.length() - 1);
        }
        // RealLiteral parses the decimal exactly into (unscaledValue, scale); rTerm wraps it as
        // __R(unscaledValue, scale) -- the same encoding RealLDT.translateLiteral produces.
        final RealLiteral real = new RealLiteral(txt);
        return getServices().getTermBuilder().rTerm(real.getUnscaledValue(), real.getScale());
    }

    /*
     * Builds a numeric function application when an argument is present like in "2(4(#))".
     * or encodes a bare integer literal in Z notation like for "42".
     */
    @Override
    public Object visitInteger(JavaKeYParser.IntegerContext ctx) {
        JavaKeYParser.TermContext child = ctx.term();
        if (child != null) {
            Function fct = functions().lookup(new Name(ctx.INT_LITERAL().getText()));
            if (fct == null) {
                semanticError(ctx, "Function symbol '%s' not found.", ctx.INT_LITERAL().getText());
            }
            JTerm childTerm = accept(child);
            return getTermFactory().createTerm(fct, childTerm);
        }
        return toZNotation(ctx.getText());
    }

    private JTerm toZNotation(String number) {
        return getTermFactory().createTerm(functions().lookup(new Name("Z")),
            toNum(number));
    }

    private JTerm toCNotation(String number) {
        return getTermFactory().createTerm(functions().lookup(new Name("C")),
            toNum(number));
    }

    private JTerm toFPNotation(String number) {
        String decBitString =
            Integer.toUnsignedString(Float.floatToIntBits(Float.parseFloat(number)));
        // toNum("0")); // soon to disappear
        return getTermFactory().createTerm(functions().lookup(new Name("FP")),
            toNum(decBitString));
    }

    private JTerm toDFPNotation(String number) {
        String decBitString =
            Long.toUnsignedString(Double.doubleToLongBits(Double.parseDouble(number)));
        return getTermFactory().createTerm(functions().lookup(new Name("DFP")),
            toNum(decBitString)); // toNum("0")); // soon to disappear
    }

    private JTerm toNum(String number) {
        String s = number;
        final boolean negative = (s.charAt(0) == '-');
        if (negative) {
            s = number.substring(1, s.length());
        }
        if (s.startsWith("0x")) {
            try {
                BigInteger bi = new BigInteger(s.substring(2), 16);
                s = bi.toString();
            } catch (NumberFormatException nfe) {
                Debug.fail("Not a hexadecimal constant (BTW, this should not have happened).");
            }
        }
        JTerm result = getTermFactory().createTerm(functions().lookup(new Name("#")));

        for (int i = 0; i < s.length(); i++) {
            result = getTermFactory()
                    .createTerm(functions().lookup(new Name(s.substring(i, i + 1))),
                        result);
        }

        if (negative) {
            result = getTermFactory().createTerm(functions().lookup(new Name("neglit")),
                result);
        }

        return result;
    }

    /*
     * private Term makeBinaryTerm(String opName, Term a, Term a1) { LDT ldt =
     * services.getTypeConverter().getLDTFor(a.sort()); if (ldt != null) { Function op =
     * ldt.getFunctionFor(opName, services); if (op == null) {
     * semanticError("Cannot resolve symbol '" + opName + "' for sort " + a.sort()); } else { a =
     * getTermFactory().createTerm(op, a, a1); return a; } } Function op = (Function)
     * functions().lookup(new Name(opName)); if(op == null) { semanticError("Function symbol '" +
     * opName + "' not found."); } a = getTermFactory().createTerm(op, a, a1); return a; }
     */


    private JTerm termForParsedVariable(ParsableVariable v, ParserRuleContext ctx) {
        if (v instanceof LogicVariable lv) {
            return capsulateTf(ctx, () -> getTermFactory().createTerm(lv));
        } else if (v instanceof LocationVariable lv) {
            return capsulateTf(ctx, () -> getTermFactory().createTerm(lv));
        } else {
            if (v instanceof JOperatorSV sv) {
                return capsulateTf(ctx, () -> getTermFactory().createTerm(sv));
            } else {
                String errorMessage = "";
                if (false) {
                    errorMessage += v + " is not a program, logic or schema variable";
                } else {
                    errorMessage += v + " is not a logic or program variable";
                }
                semanticError(null, errorMessage);
            }
        }
        return null;
    }

    public TermFactory getTermFactory() {
        return getServices().getTermFactory();
    }


    protected ImmutableSet<JModality.JavaModalityKind> opSVHelper(String opName,
            ImmutableSet<JModality.JavaModalityKind> modalityKinds) {
        if (opName.charAt(0) == '#') {
            return lookupOperatorSV(opName, modalityKinds);
        } else {
            JModality.JavaModalityKind m = JModality.JavaModalityKind.getKind(opName);
            if (m == null) {
                semanticError(null, "Unrecognised operator: " + opName);
            }
            modalityKinds = modalityKinds.add(m);
        }
        return modalityKinds;
    }


    private String getTypeList(ImmutableList<ProgramVariable> vars) {
        StringBuilder result = new StringBuilder();
        final Iterator<ProgramVariable> it = vars.iterator();
        while (it.hasNext()) {
            result.append(it.next().getContainerType().getFullName());
            if (it.hasNext()) {
                result.append(", ");
            }
        }
        return result.toString();
    }

    KeYJavaType getTypeByClassName(String s) {
        KeYJavaType kjt = null;
        try {
            kjt = getJavaInfo().getTypeByClassName(s, null);
        } catch (RuntimeException e) {
            return null;
        }

        return kjt;
    }

    private boolean isPackage(String name) {
        try {
            return getJavaInfo().isPackage(name);
        } catch (RuntimeException e) {
            // may be thrown in cases of invalid java identifiers
            return false;
        }
    }

    protected boolean isHeapTerm(JTerm term) {
        return term != null
                && term.sort() == getServices().getTypeConverter().getHeapLDT().targetSort();
    }

    private boolean isSequenceTerm(JTerm reference) {
        return reference != null && reference.sort().name().equals(SeqLDT.NAME);
    }

    private boolean isIntTerm(JTerm reference) {
        return reference.sort().name().equals(IntegerLDT.NAME);
    }

    private ImmutableSet<JModality.JavaModalityKind> lookupOperatorSV(String opName,
            ImmutableSet<JModality.JavaModalityKind> modalityKinds) {
        SchemaVariable sv = schemaVariables().lookup(new Name(opName));
        if (sv instanceof ModalOperatorSV osv) {
            modalityKinds = modalityKinds.union(osv.getModalities());
        } else {
            semanticError(null, "Schema variable " + opName + " not defined.");
        }
        return modalityKinds;
    }

    private boolean isImplicitHeap(JTerm t) {
        return getServices().getTermBuilder().getBaseHeap().equals(t);
    }

    /**
     * Guard for {@link #replaceHeap0(JTerm, JTerm, ParserRuleContext)} to protect the double
     * application of {@code @heap}.
     */
    private JTerm replaceHeap(JTerm term, JTerm heap, ParserRuleContext ctx) {
        if (explicitHeap.contains(term)) {
            return term;
        }
        JTerm t = replaceHeap0(term, heap, ctx);
        markHeapAsExplicit(t);
        return t;
    }

    private JTerm replaceHeap0(JTerm term, JTerm heap, ParserRuleContext ctx) {
        if (isSelectTerm(term)) {
            if (!isImplicitHeap(term.sub(0))) {
                // semanticError(null, "Expecting program variable heap as first argument of: %s",
                // term);
                return term;
            }
            JTerm[] params = { heap, replaceHeap(term.sub(1), heap, ctx), term.sub(2) };
            return capsulateTf(ctx,
                () -> getServices().getTermFactory().createTerm(term.op(), params));
        } else if (term.op() instanceof ObserverFunction) {
            if (!isImplicitHeap(term.sub(0))) {
                semanticError(null, "Expecting program variable heap as first argument of: %s",
                    term);
            }

            JTerm[] params = new JTerm[term.arity()];
            params[0] = heap;
            params[1] = replaceHeap(term.sub(1), heap, ctx);
            for (int i = 2; i < params.length; i++) {
                params[i] = term.sub(i);
            }

            return capsulateTf(ctx,
                () -> getServices().getTermFactory().createTerm(term.op(), params));

        }
        return term;
    }

    /**
     * Replace standard heap by another heap in an observer function.
     */
    protected JTerm heapSelectionSuffix(JTerm term, JTerm heap, ParserRuleContext ctx) {
        if (!isHeapTerm(heap)) {
            semanticError(null, "Expecting term of type Heap but sort is %s for term %s",
                heap.sort(), term);
        }
        JTerm result = replaceHeap(term, heap, ctx);
        return result;
    }

    private IProgramMethod getStaticQuery(String className, String methodName) {
        KeYJavaType kjt = getTypeByClassName(className);
        return getStaticQuery(kjt, methodName);
    }

    private IProgramMethod getStaticQuery(KeYJavaType kjt, String methodName) {
        if (kjt != null) {
            final JavaInfo javaInfo = getJavaInfo();
            final String name = kjt.getFullName() + "::" + methodName;
            for (IProgramMethod pm : javaInfo.getAllProgramMethods(kjt)) {
                if (pm != null && pm.isStatic() && pm.name().toString().equals(name)) {
                    return pm;
                }
            }
        }
        return null;
    }

    private JavaQuery splitJava(List<String> parts) {
        String packageName = null;
        String className = null;
        List<String> attributeName = null;
        int i = 0;
        for (; i < parts.size(); i++) {
            String test = parts.stream().limit(i).collect(Collectors.joining("."));
            if (isPackage(test)) {
                packageName = test;
            } else if (packageName != null) {
                break;
            }
        }

        KeYJavaType kjt = null;
        final long packageEnd = i - 1;
        for (i = 0; i < parts.size(); i++) {
            String test = parts.stream()
                    // .skip(packageEnd)
                    .limit(i + packageEnd).collect(Collectors.joining("."));
            kjt = getTypeByClassName(test);
            if (kjt != null) {
                className = test;
            } else if (className != null) {
                kjt = getTypeByClassName(className);
                break;
            }
        }
        int classEnd = i - 1;
        attributeName = parts.stream().skip(classEnd).collect(Collectors.toList());
        return (new JavaQuery(packageName, className, attributeName, kjt));
    }

    @Override
    public Object visitProofScript(JavaKeYParser.ProofScriptContext ctx) {
        return null;// Do not traverse into proof scripts.
    }

    public void setAbbrevMap(AbbrevMap abbrevMap) {
        this.abbrevMap = abbrevMap;
    }

    public AbbrevMap getAbbrevMap() {
        return abbrevMap;
    }

    public static class PairOfStringAndJavaBlock {
        String opName;
        JavaBlock javaBlock;
    }

    /*
     * private boolean isStaticAttribute(String dotName) { final JavaInfo javaInfo = getJavaInfo();
     * String[] javaParts = splitJava(dotName); KeYJavaType kjt = getTypeByClassName(javaParts[1]);
     * if (kjt != null) { ProgramVariable maybeAttr = javaInfo.getAttribute(javaParts[2], kjt); if
     * (maybeAttr != null) { return true; } } return false; }
     */
}


record JavaQuery(String packageName, String className, List<String> attributeNames,
        KeYJavaType kjt) {
}
