/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.*;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.expression.literal.*;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.ldt.*;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ArraySort;
import de.uka.ilkd.key.proof.OpReplacer;
import de.uka.ilkd.key.speclang.HeapContext;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.speclang.jml.translation.JMLResolverManager;
import de.uka.ilkd.key.speclang.njml.OverloadedOperatorHandler.JMLOperator;
import de.uka.ilkd.key.speclang.translation.SLExceptionFactory;
import de.uka.ilkd.key.speclang.translation.SLExpression;
import de.uka.ilkd.key.speclang.translation.SLParameters;
import de.uka.ilkd.key.speclang.translation.SLTranslationException;
import de.uka.ilkd.key.util.InfFlowSpec;
import de.uka.ilkd.key.util.TermUtil;
import de.uka.ilkd.key.util.mergerule.MergeParamsSpec;
import de.uka.ilkd.key.util.parsing.BuildingException;

import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.Pair;
import org.key_project.util.parsing.Location;

import com.github.javaparser.JavaToken;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.jml.body.JmlClassAccessibleDeclaration;
import com.github.javaparser.ast.jml.body.JmlMethodDeclaration;
import com.github.javaparser.ast.jml.body.JmlRepresentsDeclaration;
import com.github.javaparser.ast.jml.clauses.*;
import com.github.javaparser.ast.jml.expr.*;
import com.github.javaparser.ast.jml.stmt.JmlMergePointStmt;
import com.github.javaparser.ast.jml.type.JmlLogicType;
import com.github.javaparser.ast.key.KeyPassiveExpression;
import com.github.javaparser.ast.type.PrimitiveType.Primitive;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.speclang.njml.OverloadedOperatorHandler.JMLOperator.*;
import static java.lang.String.format;
import static java.util.Objects.requireNonNull;

/**
 * Translates JMLtk AST nodes directly into KeY specification terms. There is no text
 * re-serialization or re-parsing in between.
 */
class JmlAstTranslator {

    private static final String[] DISCOURAGED_CLAUSE_NAMES =
        { "assigning", "assigns", "modifying", "modifies", "writing", "writes" };

    private final Services services;
    private final TermBuilder tb;
    private final JavaInfo javaInfo;
    private final KeYJavaType containerType;
    private final HeapLDT heapLDT;
    private final LocSetLDT locSetLDT;
    private final BooleanLDT booleanLDT;
    private final SortLDT sortLDT;
    private final SLExceptionFactory exc;
    private final JmlTermFactory termFactory;
    private final LocationVariable selfVar;
    private final ImmutableList<LocationVariable> paramVars;
    private final LocationVariable resultVar;
    private final LocationVariable excVar;
    private final Map<LocationVariable, JTerm> atPres;
    private final Map<LocationVariable, JTerm> atBefores;
    private final JMLResolverManager resolverManager;

    JmlAstTranslator(Services services, KeYJavaType specInClass, LocationVariable self,
            SpecMathMode specMathMode, ImmutableList<LocationVariable> paramVars,
            LocationVariable result, LocationVariable exc, Map<LocationVariable, JTerm> atPres,
            Map<LocationVariable, JTerm> atBefores) {
        assert self == null || specInClass != null;
        this.services = services;
        this.tb = services.getTermBuilder();
        this.javaInfo = services.getJavaInfo();
        this.containerType = specInClass;
        this.heapLDT = services.getTypeConverter().getHeapLDT();
        this.locSetLDT = services.getTypeConverter().getLocSetLDT();
        this.booleanLDT = services.getTypeConverter().getBooleanLDT();
        this.sortLDT = services.getTypeConverter().getSortLDT();
        this.exc = new SLExceptionFactory(null, 1, 0);
        this.selfVar = self;
        this.paramVars = paramVars;
        this.resultVar = result;
        this.excVar = exc;
        this.atPres = atPres;
        this.atBefores = atBefores;
        this.termFactory = new JmlTermFactory(this.exc, services,
            specMathMode == null ? SpecMathMode.defaultMode() : specMathMode);
        this.resolverManager =
            new JMLResolverManager(this.javaInfo, specInClass, null, selfVar, this.exc);
        resolverManager.pushLocalVariablesNamespace();
        if (paramVars != null) {
            resolverManager.putIntoTopLocalVariablesNamespace(paramVars);
        }
        if (resultVar != null) {
            resolverManager.putIntoTopLocalVariablesNamespace(resultVar);
        }
    }

    // -------------------------------------------------------------------------
    // entry points
    // -------------------------------------------------------------------------

    Object interpret(JmlAst ast) {
        var file = ast.getLocation().getFileUri();
        if (file != null && file.getPath() != null && file.getPath().endsWith(".jml")) {
            // a .jml file has its own imports, see JmlScope
            resolverManager.setSourceName(file.toString());
        }
        if (ast.synthetic != null) {
            return switch (ast.synthetic) {
                case ASSIGNABLE_NOTHING -> new SLExpression(
                    termFactory.assignable(tb.strictlyNothing()));
                case ASSIGNABLE_FREE_NOTHING -> new SLExpression(
                    termFactory.assignable(tb.strictlyNothing()));
            };
        }
        Node node = requireNonNull(ast.node);
        return interpret(node);
    }

    Object interpret(Node node) {
        if (node instanceof JmlClause clause) {
            return interpretClause(clause);
        }
        if (node instanceof JmlClassAccessibleDeclaration decl) {
            return translateDepends(decl);
        }
        if (node instanceof JmlRepresentsDeclaration decl) {
            return translateRepresents(decl);
        }
        if (node instanceof JmlMethodDeclaration wrapper) {
            return interpretModelMethod(wrapper.getMethodDeclaration());
        }
        if (node instanceof com.github.javaparser.ast.body.MethodDeclaration method) {
            return interpretModelMethod(method);
        }
        if (node instanceof JmlMergePointStmt mergePoint) {
            return translateMergePoint(mergePoint);
        }
        if (node instanceof Expression expression) {
            return acceptExpression(expression);
        }
        if (node instanceof com.github.javaparser.ast.type.Type type) {
            return new SLExpression(resolveType(type));
        }
        throw new IllegalArgumentException("Unsupported JML node: " + node.getClass());
    }

    Object interpretClause(JmlClause clause) {
        if (clause instanceof JmlSimpleExprClause simple) {
            return acceptExpression(simple.getExpression());
        }
        if (clause instanceof JmlMultiExprClause multi) {
            return interpretMultiClause(multi);
        }
        if (clause instanceof JmlLabeledClause labeled) {
            return interpretLabeledClause(labeled);
        }
        if (clause instanceof JmlSignalsClause signals) {
            return interpretSignalsClause(signals);
        }
        if (clause instanceof JmlSignalsOnlyClause signalsOnly) {
            return interpretSignalsOnlyClause(signalsOnly);
        }
        if (clause instanceof JmlInfFlowClause infFlow) {
            return interpretInfFlowClause(infFlow);
        }
        if (clause instanceof JmlOldClause old) {
            return acceptExpression(old.getDeclarations());
        }
        throw new IllegalArgumentException(
            "Unsupported contract clause: " + clause.getClass().getSimpleName() + " " + clause);
    }

    private Object interpretMultiClause(JmlMultiExprClause clause) {
        switch (clause.getKind().getValue()) {
            case ASSIGNABLE, ASSIGNABLE_REDUNDANTLY, MODIFIABLE, MODIFIABLE_REDUNDANTLY, MODIFIES,
                    MODIFIES_REDUNDANTLY, ASSIGNABLE_FREE -> {
                if (clause.getExpressions().size() == 1
                        && isSpecialLocsetName(clause.getExpressions().get(0),
                            "\\strictly_nothing")) {
                    return new SLExpression(termFactory.assignable(tb.strictlyNothing()));
                }
                final JTerm locs = translateStoreRefUnion(clause.getExpressions());
                return new SLExpression(termFactory.assignable(locs));
            }
            case ACCESSIBLE, CALLABLE, CALLABLE_REDUNDANTLY -> {
                final JTerm locs = translateStoreRefUnion(clause.getExpressions());
                return new SLExpression(termFactory.accessible(locs));
            }
            case MEASURED_BY -> {
                List<SLExpression> seq =
                    clause.getExpressions().stream().map(this::acceptExpression).toList();
                Optional<SLExpression> t = seq.stream()
                        .reduce((a, b) -> new SLExpression(tb.pair(a.getTerm(), b.getTerm())));
                return t.orElse(seq.get(0));
            }
            case DIVERGES, DIVERGES_REDUNDANTLY -> {
                List<SLExpression> seq =
                    clause.getExpressions().stream().map(this::acceptExpression).toList();
                return seq.get(0);
            }
            default -> throw new IllegalArgumentException(
                "Unsupported contract clause: " + clause.getKind() + " " + clause);
        }
    }

    private Object interpretLabeledClause(JmlLabeledClause clause) {
        String label = clause.getLabel().map(SimpleName::asString).orElse("");
        SLExpression pred = acceptExpression(clause.getExpression());
        return switch (clause.getKind().getValue()) {
            case BREAKS, BREAKS_REDUNDANTLY -> termFactory.createBreaks(pred.getTerm(), label);
            case CONTINUES, CONTINUES_REDUNDANTLY ->
                termFactory.createContinues(pred.getTerm(), label);
            default -> throw new IllegalArgumentException(
                "Unsupported labeled clause kind: " + clause.getKind());
        };
    }

    private Object interpretSignalsClause(JmlSignalsClause clause) {
        Parameter param = clause.getParameter();
        KeYJavaType excType = resolveType(param.getType());
        String vName = param.getNameAsString();
        LogicVariable eVar = null;
        boolean explicitName = !"\\exception".equals(vName);
        if (explicitName) {
            eVar = new LogicVariable(new Name(vName), excType.getSort());
            resolverManager.pushLocalVariablesNamespace();
            resolverManager.putIntoTopLogicVariablesNamespace(eVar, excType);
        }
        SLExpression result = clause.getExpression() == null ? new SLExpression(tb.tt())
                : acceptExpression(clause.getExpression());
        if (explicitName) {
            resolverManager.popLocalVariablesNamespace();
        }
        JTerm r = termFactory.signals(result.getTerm(), eVar, excVar, excType);
        return new SLExpression(r);
    }

    private Object interpretSignalsOnlyClause(JmlSignalsOnlyClause clause) {
        ImmutableList<KeYJavaType> typeList = ImmutableList.nil();
        for (com.github.javaparser.ast.type.Type type : clause.getTypes()) {
            if ("\\nothing".equals(type.asString())) {
                continue;
            }
            typeList = typeList.append(resolveType(type));
        }
        JTerm t = termFactory.signalsOnly(typeList, excVar);
        return new SLExpression(t);
    }

    private Object interpretInfFlowClause(JmlInfFlowClause clause) {
        final ImmutableList<JTerm> determined = terms(clause.getBy());
        final NodeList<Expression> byExpressions = clause.getDeclassifies();
        final boolean byItself = byExpressions.size() == 1
                && byExpressions.get(0) instanceof NameExpr name
                && "\\itself".equals(name.getNameAsString());
        ImmutableList<JTerm> by = terms(byExpressions);
        ImmutableList<JTerm> decl = terms(clause.getErases());
        ImmutableList<JTerm> erases = terms(clause.getExpressions());
        ImmutableList<JTerm> newObs = terms(clause.getNewObjects());

        // JMLtk's typed AST keeps only the last expression list of each repeated
        // \declassifies/\erases/\new_objects section. Recover the complete sections from the
        // clause's token range and parse only those expression lists with JMLtk again.
        final InfFlowTails tails = parseInfFlowTails(clause);
        if (tails != null) {
            decl = tails.declassifies;
            erases = tails.erases;
            newObs = tails.newObjects;
        }

        if (clause.getKind().getValue() == JmlClauseKeyword.DETERMINES) {
            if (byItself) {
                by = determined;
            }
            return new InfFlowSpec(by.append(decl), determined.append(erases), newObs);
        } else if (clause.getKind().getValue() == JmlClauseKeyword.LOOP_DETERMINES) {
            return new InfFlowSpec(determined, determined, newObs);
        } else if (clause.getKind().getValue() == JmlClauseKeyword.SEPARATES) {
            return new InfFlowSpec(determined.append(decl), determined.append(erases), newObs);
        } else if (clause.getKind().getValue() == JmlClauseKeyword.LOOP_SEPARATES) {
            return new InfFlowSpec(determined, determined, newObs);
        }
        throw new IllegalArgumentException(
            "Unsupported information flow clause kind: " + clause.getKind());
    }

    private record InfFlowTails(ImmutableList<JTerm> declassifies, ImmutableList<JTerm> erases,
            ImmutableList<JTerm> newObjects) {
    }

    /**
     * Parses all repeated information-flow tail sections from the JMLtk token range. Returns
     * {@code null} if the clause has no token range or no tail section, in which case the caller
     * uses the AST getters.
     */
    private @Nullable InfFlowTails parseInfFlowTails(JmlInfFlowClause clause) {
        if (clause.getTokenRange().isEmpty()) {
            return null;
        }
        ImmutableList<JTerm> decl = ImmutableList.nil();
        ImmutableList<JTerm> erases = ImmutableList.nil();
        ImmutableList<JTerm> newObs = ImmutableList.nil();
        String currentKind = null;
        StringBuilder currentText = new StringBuilder();
        boolean foundTail = false;
        int depth = 0;
        for (JavaToken token : clause.getTokenRange().get()) {
            final String text = token.getText();
            if (text.isBlank() || text.startsWith("//") || text.startsWith("/*")) {
                continue;
            }
            if (depth == 0 && ("\\declassifies".equals(text) || "\\erases".equals(text)
                    || "\\new_objects".equals(text))) {
                if (currentKind != null) {
                    ImmutableList<JTerm> parsed =
                        parseInfFlowExpressionList(currentText.toString());
                    if ("\\declassifies".equals(currentKind)) {
                        decl = decl.append(parsed);
                    } else if ("\\erases".equals(currentKind)) {
                        erases = erases.append(parsed);
                    } else {
                        newObs = newObs.append(parsed);
                    }
                }
                currentKind = text;
                currentText.setLength(0);
                foundTail = true;
                continue;
            }
            if (currentKind != null && depth == 0 && ";".equals(text)) {
                break;
            }
            if ("(".equals(text) || "[".equals(text) || "{".equals(text)) {
                depth++;
            } else if ((")".equals(text) || "]".equals(text) || "}".equals(text)) && depth > 0) {
                depth--;
            }
            if (currentKind != null) {
                if (currentText.length() > 0) {
                    currentText.append(' ');
                }
                currentText.append(text);
            }
        }
        if (!foundTail) {
            return null;
        }
        if (currentKind != null) {
            ImmutableList<JTerm> parsed = parseInfFlowExpressionList(currentText.toString());
            if ("\\declassifies".equals(currentKind)) {
                decl = decl.append(parsed);
            } else if ("\\erases".equals(currentKind)) {
                erases = erases.append(parsed);
            } else {
                newObs = newObs.append(parsed);
            }
        }
        return new InfFlowTails(decl, erases, newObs);
    }

    private ImmutableList<JTerm> parseInfFlowExpressionList(String text) {
        final String stripped = text.strip();
        if (stripped.isEmpty() || "\\nothing".equals(stripped)) {
            return ImmutableList.nil();
        }
        JmlClause clause = JmlFacade.parseClause("determines " + stripped + " \\by \\itself;");
        return terms(((JmlInfFlowClause) clause).getBy());
    }

    private ImmutableList<JTerm> terms(NodeList<Expression> expressions) {
        ImmutableList<JTerm> result = ImmutableList.nil();
        for (Expression expression : expressions) {
            if (isSpecialLocsetName(expression, "\\nothing")
                    || (expression instanceof NameExpr n
                            && "\\itself".equals(n.getNameAsString()))) {
                return ImmutableList.nil();
            }
            result = result.append(acceptExpression(expression).getTerm());
        }
        return termFactory.infflowspeclist(result);
    }

    // -------------------------------------------------------------------------
    // expressions
    // -------------------------------------------------------------------------

    private SLExpression acceptExpression(Expression expr) {
        Object result = interpretExpression(expr);
        if (result instanceof SLExpression sl) {
            return sl;
        }
        if (result instanceof JTerm term) {
            return new SLExpression(term);
        }
        throw new IllegalArgumentException(
            "Expected expression term for " + expr.getClass().getSimpleName() + ": " + expr);
    }

    private Object interpretExpression(Expression expr) {
        if (expr instanceof EnclosedExpr e) {
            return acceptExpression(e.getInner());
        }
        if (expr instanceof NameExpr e) {
            return visitName(e);
        }
        if (expr instanceof FieldAccessExpr e) {
            return visitFieldAccess(e);
        }
        if (expr instanceof MethodCallExpr e) {
            return visitMethodCall(e);
        }
        if (expr instanceof ArrayAccessExpr e) {
            return visitArrayAccess(e);
        }
        if (expr instanceof ThisExpr e) {
            return visitThis(e);
        }
        if (expr instanceof SuperExpr e) {
            return visitSuper(e);
        }
        if (expr instanceof BooleanLiteralExpr e) {
            return new SLExpression(e.getValue() ? tb.tt() : tb.ff());
        }
        if (expr instanceof NullLiteralExpr e) {
            return new SLExpression(tb.NULL());
        }
        if (expr instanceof IntegerLiteralExpr e) {
            return translateIntegerLiteral(e);
        }
        if (expr instanceof LongLiteralExpr e) {
            return translateLongLiteral(e);
        }
        if (expr instanceof DoubleLiteralExpr e) {
            String text = e.toString();
            boolean isFloat = text.endsWith("f") || text.endsWith("F");
            if (isFloat) {
                JTerm lit = services.getTypeConverter().getFloatLDT()
                        .translateLiteral(new FloatLiteral(text), services);
                return new SLExpression(lit,
                    javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_FLOAT));
            }
            JTerm lit = services.getTypeConverter().getDoubleLDT()
                    .translateLiteral(new DoubleLiteral(text), services);
            return new SLExpression(lit,
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_DOUBLE));
        }
        if (expr instanceof CharLiteralExpr e) {
            JTerm charLit = services.getTypeConverter().getIntegerLDT()
                    .translateLiteral(new CharLiteral(e.toString()), services);
            return new SLExpression(charLit, javaInfo.getKeYJavaType("char"));
        }
        if (expr instanceof StringLiteralExpr e) {
            return translateStringLiteral(e);
        }
        if (expr instanceof BinaryExpr e) {
            return visitBinary(e);
        }
        if (expr instanceof JmlBinaryInfixExpr e) {
            return visitJmlBinary(e);
        }
        if (expr instanceof JmlMultiCompareExpr e) {
            return visitMultiCompare(e);
        }
        if (expr instanceof UnaryExpr e) {
            return visitUnary(e);
        }
        if (expr instanceof ConditionalExpr e) {
            SLExpression cond = acceptExpression(e.getCondition());
            SLExpression then = acceptExpression(e.getThenExpr());
            SLExpression else_ = acceptExpression(e.getElseExpr());
            return termFactory.ite(cond, then, else_);
        }
        if (expr instanceof CastExpr e) {
            KeYJavaType rtype = resolveType(e.getType());
            SLExpression result = acceptExpression(e.getExpression());
            return termFactory.cast(rtype, result);
        }
        if (expr instanceof InstanceOfExpr e) {
            SLExpression result = acceptExpression(e.getExpression());
            KeYJavaType rtype = resolveType(e.getType());
            final ParametricFunctionInstance f =
                services.getJavaDLTheory().getInstanceofSymbol(rtype.getSort(), services);
            return new SLExpression(tb.and(tb.not(tb.equals(result.getTerm(), tb.NULL())),
                tb.equals(tb.func(f, result.getTerm()), tb.TRUE())));
        }
        if (expr instanceof JmlQuantifiedExpr e) {
            return visitQuantified(e);
        }
        if (expr instanceof JmlLetExpr e) {
            return visitLet(e);
        }
        if (expr instanceof JmlLabelExpr e) {
            return visitLabelExpr(e);
        }
        if (expr instanceof JmlSetComprehensionExpr e) {
            return visitSetComprehension(e);
        }
        if (expr instanceof JmlTypeExpr e) {
            return new SLExpression(resolveType(e.getType()));
        }
        if (expr instanceof TypeExpr e) {
            return new SLExpression(resolveType(e.getType()));
        }
        if (expr instanceof ClassExpr e) {
            raiseError(e, "Class literals are not supported in JML specifications.");
        }
        if (expr instanceof ArrayCreationExpr || expr instanceof ObjectCreationExpr) {
            raiseError(expr, "Object creation with 'new' is not supported in specifications.");
        }
        if (expr instanceof ArrayInitializerExpr e) {
            raiseError(e, "Array initializers are not allowed in JML specifications.");
        }
        if (expr instanceof AssignExpr e) {
            raiseError(e, "Assignments are not supported in JML expressions.");
        }
        if (expr instanceof KeyPassiveExpression e) {
            return acceptExpression(e.getExpr());
        }
        throw new IllegalArgumentException(
            "Unsupported JML expression: " + expr.getClass().getSimpleName() + " " + expr);
    }

    private SLExpression translateIntegerLiteral(IntegerLiteralExpr e) {
        String text = e.toString();
        try {
            Literal literal = new IntLiteral(text);
            JTerm intLit =
                services.getTypeConverter().getIntegerLDT().translateLiteral(literal, services);
            return new SLExpression(intLit,
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_INT));
        } catch (NumberFormatException ex) {
            raiseError(e, ex);
            return null;
        }
    }

    private SLExpression translateLongLiteral(LongLiteralExpr e) {
        String text = e.toString();
        try {
            Literal literal = new LongLiteral(text);
            JTerm intLit =
                services.getTypeConverter().getIntegerLDT().translateLiteral(literal, services);
            return new SLExpression(intLit,
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LONG));
        } catch (NumberFormatException ex) {
            raiseError(e, ex);
            return null;
        }
    }

    private SLExpression translateStringLiteral(StringLiteralExpr e) {
        String text = e.toString();
        if (!text.startsWith("\"")) {
            text = "\"" + e.asString() + "\"";
        }
        JTerm charListTerm =
            services.getTypeConverter().convertToLogicElement(new StringLiteral(text));
        Function strPool =
            services.getNamespaces().functions().lookup(CharListLDT.STRINGPOOL_NAME);
        if (strPool == null) {
            raiseError(e,
                "String literals used in specification, but string pool function not found");
        }
        JTerm stringTerm = tb.func(strPool, charListTerm);
        return new SLExpression(stringTerm, javaInfo.getKeYJavaType("java.lang.String"));
    }

    private SLExpression visitThis(ThisExpr e) {
        if (selfVar == null) {
            raiseError(e, "Cannot access \"this\" in a static context!");
        }
        if (e.getTypeName().isPresent()) {
            final KeYJavaType self = javaInfo.getKeYJavaType(selfVar.sort());
            final KeYJavaType type =
                javaInfo.getTypeByClassName(e.getTypeName().get().asString(), containerType);
            final JTerm instance = type == null ? null
                    : javaInfo.enclosingClasses().instance(tb.var(selfVar), self, type);
            if (instance == null) {
                raiseError(e, "%s.this: %s is neither the class %s nor a class that encloses it.",
                    e.getTypeName().get(), e.getTypeName().get(), self.getFullName());
            }
            return new SLExpression(instance, type);
        }
        return new SLExpression(tb.var(selfVar), selfVar.getKeYJavaType());
    }

    private SLExpression visitSuper(SuperExpr e) {
        if (selfVar == null) {
            raiseError(e, "Cannot access \"super\" in a static context!");
        }
        final KeYJavaType selfType = selfVar.getKeYJavaType();
        if (e.getTypeName().isEmpty()) {
            KeYJavaType superType = javaInfo.getSuperclass(selfType);
            if (superType == null) {
                raiseError(e, "%s has no superclass.", selfType.getFullName());
            }
            return new SLExpression(tb.var(selfVar), superType);
        }
        final String typeName = e.getTypeName().get().asString();
        final KeYJavaType enclosing =
            javaInfo.getTypeByClassName(typeName, containerType);
        if (enclosing == null) {
            raiseError(e, "Unknown enclosing class in \"%s.super\".", typeName);
        }
        if (javaInfo.isInterface(enclosing)) {
            return new SLExpression(tb.var(selfVar), enclosing);
        }
        final JTerm instance = javaInfo.enclosingClasses().instance(tb.var(selfVar), selfType,
            enclosing);
        if (instance == null) {
            raiseError(e, "%s.super: %s is neither the class %s nor a class that encloses it.",
                typeName, typeName, selfType.getFullName());
        }
        final KeYJavaType superType = javaInfo.getSuperclass(enclosing);
        if (superType == null) {
            raiseError(e, "%s has no superclass.", typeName);
        }
        return new SLExpression(instance, superType);
    }

    private SLExpression visitName(NameExpr e) {
        String name = e.getNameAsString();
        if (name.startsWith("\\")) {
            return translateBackslashName(e, name);
        }
        SLExpression result = lookupIdentifier(name, null, null, e);
        if (result == null) {
            raiseError(e,
                format("Cannot resolve '%s'. No variable, field, model field, or type with this "
                    + "name is in scope here (check for typos).", name));
        }
        return result;
    }

    private SLExpression translateBackslashName(Node node, String name) {
        switch (name) {
            case "\\result" -> {
                if (resultVar == null) {
                    raiseError(node, "\\result used in wrong context");
                }
                return new SLExpression(tb.var(resultVar), resultVar.getKeYJavaType());
            }
            case "\\exception" -> {
                if (excVar == null) {
                    raiseError(node, "\\exception may only appear in determines clauses");
                }
                return new SLExpression(tb.var(excVar), excVar.getKeYJavaType());
            }
            case "\\inv" -> {
                return termFactory.createInv(selfVar == null ? null : tb.var(selfVar),
                    containerType);
            }
            case "\\inv_free" -> {
                return termFactory.createInvFree(selfVar == null ? null : tb.var(selfVar),
                    containerType);
            }
            case "\\nothing" -> {
                return new SLExpression(tb.empty());
            }
            case "\\not_specified" -> {
                return new SLExpression(tb.createdLocs());
            }
            case "\\everything" -> {
                return new SLExpression(tb.createdLocs());
            }
            case "\\strictly_nothing" -> {
                return new SLExpression(tb.strictlyNothing());
            }
            case "\\seq_empty" -> {
                return new SLExpression(tb.seqEmpty());
            }
            case "\\map_empty" -> {
                return termFactory.translateMapExpressionToJDL("\\map_empty", null, services);
            }
            case "\\lockset" -> {
                return termFactory.createSkolemExprObject("\\lockset");
            }
            case "\\index" -> {
                return termFactory.index();
            }
            case "\\values" -> {
                return termFactory.values();
            }
            case "\\empty" -> {
                return termFactory.empty(javaInfo);
            }
            case "\\not_assigned" -> {
                return termFactory.createSkolemExprBool(name);
            }
            case "\\elemtype" -> {
                raiseError(node, "The \\elemtype function is not supported");
                return null;
            }
            default -> {
                if (name.startsWith("\\dl_")) {
                    return termFactory.dlKeyword(name, ImmutableList.nil());
                }
                if (JmlTermFactory.jml2jdl.containsKey(name) || name.equals("\\map_empty")) {
                    return termFactory.translateMapExpressionToJDL(name, null, services);
                }
                SLExpression result = lookupIdentifier(name, null, null, node);
                if (result == null) {
                    raiseError(node, "Unknown identifier " + name);
                }
                return result;
            }
        }
    }

    private SLExpression visitFieldAccess(FieldAccessExpr e) {
        String name = e.getNameAsString();
        Expression scopeExpr = e.getScope();
        if (scopeExpr instanceof ArrayAccessExpr access
                && access.getIndex() instanceof NameExpr index
                && "*".equals(index.getNameAsString())) {
            return translateArrayStarField(acceptOrNull(access.getName()), name, e);
        }
        SLExpression receiver = acceptOrNull(scopeExpr);
        if ("*".equals(name)) {
            if (receiver == null) {
                raiseError(e, "Unknown reference to " + e);
            }
            return new SLExpression(tb.allFields(receiver.getTerm()),
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
        }
        if ("\\transient".equals(name)) {
            if (receiver == null) {
                raiseError(e, "Unknown reference to " + e);
            }
            return lookupIdentifier("$transient", receiver, null, e);
        }
        if ("\\inv".equals(name)) {
            if (receiver == null) {
                raiseError(e, "Unknown reference to " + e);
            }
            return termFactory.createInv(receiver.getTerm(), receiver.getType());
        }
        if ("\\inv_free".equals(name)) {
            if (receiver == null) {
                raiseError(e, "Unknown reference to " + e);
            }
            return termFactory.createInvFree(receiver.getTerm(), receiver.getType());
        }
        if ("\\type".equals(name)) {
            return new SLExpression(resolveTypeFromExpression(scopeExpr));
        }
        if (receiver != null) {
            try {
                return lookupIdentifier(name, receiver, null, e);
            } catch (RuntimeException ex) {
                if (receiver.isTerm()) {
                    throw ex;
                }
            }
        }
        SLExpression result = null;
        try {
            result = lookupIdentifier(qualifiedName(e), null, null, e);
        } catch (RuntimeException ex) {
            if (receiver != null) {
                throw ex;
            }
        }
        if (result == null && receiver == null) {
            raiseError(e,
                format("Cannot resolve '%s'. No variable, field, model field, or type with this "
                    + "name is in scope here (check for typos).", qualifiedName(e)));
        }
        return result;
    }

    private SLExpression acceptOrNull(Expression expr) {
        try {
            SLExpression result = acceptExpression(expr);
            return result;
        } catch (BuildingException | IllegalArgumentException ex) {
            return null;
        }
    }

    /**
     * Translates the store references {@code a[*].f} and {@code a[*].*}: the field, or all fields,
     * of every element of the array {@code a}.
     */
    private SLExpression translateArrayStarField(SLExpression array, String name, Expression e) {
        if (array == null || array.getType() == null
                || !(array.getType().getJavaType() instanceof ArrayType arrayType)) {
            raiseError(e, "The [*] suffix can only be applied to arrays");
            return null;
        }
        KeYJavaType elementType = arrayType.getBaseType().getKeYJavaType();
        LogicVariable index = new LogicVariable(new Name(tb.newName("i")),
            javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT).getSort());
        JTerm arrayTerm = array.getTerm();
        JTerm guard = tb.and(tb.leq(tb.zero(), tb.var(index)),
            tb.lt(tb.var(index), tb.dotLength(arrayTerm)));
        JTerm element = tb.dotArr(arrayTerm, tb.var(index));
        JTerm locations;
        if ("*".equals(name)) {
            locations = tb.allFields(element);
        } else {
            ProgramVariable attribute = javaInfo.getAttribute(name, elementType);
            if (!(attribute instanceof LocationVariable fieldVariable)) {
                raiseError(e, "Cannot resolve field '" + name + "' in " + elementType);
                return null;
            }
            locations = tb.singleton(element,
                tb.func(heapLDT.getFieldSymbolForPV(fieldVariable, services)));
        }
        return new SLExpression(
            tb.infiniteUnion(new QuantifiableVariable[] { index }, guard, locations));
    }

    private SLExpression visitArrayAccess(ArrayAccessExpr e) {
        SLExpression receiver = acceptOrNull(e.getName());
        if (receiver == null) {
            raiseError(e, "Unknown reference to " + e);
        }
        Expression index = e.getIndex();
        SLExpression rangeFrom = null;
        SLExpression rangeTo = null;
        if (index instanceof NameExpr n && "*".equals(n.getNameAsString())) {
            // star
        } else if (index instanceof BinaryExpr b
                && b.getOperator() == BinaryExpr.Operator.RANGE) {
            rangeFrom = acceptExpression(b.getLeft());
            rangeTo = acceptExpression(b.getRight());
        } else if (index instanceof ConditionalExpr c
                && c.getElseExpr() instanceof BinaryExpr r
                && r.getOperator() == BinaryExpr.Operator.RANGE) {
            SLExpression cond = acceptExpression(c.getCondition());
            SLExpression then = acceptExpression(c.getThenExpr());
            SLExpression left = acceptExpression(r.getLeft());
            rangeFrom = termFactory.ite(cond, then, left);
            rangeTo = acceptExpression(r.getRight());
        } else {
            rangeFrom = acceptExpression(index);
        }
        return termFactory.arrayRef(receiver, qualifiedName(e.getName()), rangeFrom, rangeTo);
    }

    private SLExpression visitMethodCall(MethodCallExpr e) {
        String name = e.getNameAsString();
        if (name.startsWith("\\")) {
            SLExpression builtin = translateBuiltinCall(e, name);
            if (builtin != null) {
                return builtin;
            }
        }
        ImmutableList<SLExpression> argList = translateArguments(e.getArguments());
        SLParameters params = getSlParametersWithHeap(argList);
        if (e.getScope().isEmpty()) {
            SLExpression result = lookupIdentifier(name, null, params, e);
            if (result == null) {
                raiseError(e, format("Method %s(%s) not found!", name,
                    createSignatureString(params.parameters())));
            }
            checkStateCount(result, name, e);
            return result;
        }
        Expression scopeExpr = e.getScope().get();
        SLExpression receiver = acceptOrNull(scopeExpr);
        if (receiver == null) {
            String scopeName = qualifiedName(scopeExpr);
            SLExpression scopeResolved = lookupIdentifier(scopeName, null, null, e);
            if (scopeResolved != null) {
                receiver = scopeResolved;
            }
        }
        if (receiver != null) {
            SLExpression result = lookupIdentifier(name, receiver, params, e);
            if (result != null) {
                checkStateCount(result, name, e);
                return result;
            }
        }
        SLExpression result = lookupIdentifier(qualifiedName(e), null, params, e);
        if (result != null) {
            checkStateCount(result, name, e);
            return result;
        }
        raiseError(e, format("Method %s(%s) not found!", name,
            createSignatureString(params.parameters())));
        return null;
    }

    private void checkStateCount(SLExpression result, String name, Node node) {
        if (result.getTerm() != null && result.getTerm().op() instanceof IProgramMethod pm
                && pm.getStateCount() > 1
                && (atPres == null || atPres.get(getBaseHeap()) == null)) {
            raiseError(node, "Two-state model method " + name + " not allowed in this context!");
        }
    }

    private SLExpression translateBuiltinCall(MethodCallExpr e, String name) {
        NodeList<Expression> args = e.getArguments();
        switch (name) {
            case "\\old" -> {
                if (atPres == null || atPres.get(getBaseHeap()) == null) {
                    raiseError(e, "JML construct \\old not allowed in this context.");
                }
                SLExpression result = acceptExpression(args.get(0));
                if (args.size() > 1) {
                    exc.addIgnoreWarning("\\old with label", e);
                }
                return convertResult(result, this::convertToOld);
            }
            case "\\before" -> {
                if (atBefores == null || atBefores.get(getBaseHeap()) == null) {
                    raiseError(e, "JML construct \\before not allowed in this context.");
                }
                return convertResult(acceptExpression(args.get(0)), this::convertToBefore);
            }
            case "\\backup" -> {
                SLExpression result = acceptExpression(args.get(0));
                if (atPres == null || atPres.get(getSavedHeap()) == null) {
                    raiseError(e, "JML construct \\backup not allowed in this context.");
                }
                return convertResult(result, this::convertToBackup);
            }
            case "\\permission" -> {
                SLExpression result = acceptExpression(args.get(0));
                return new SLExpression(convertToPermission(result.getTerm(), e));
            }
            case "\\nonnullelements", "\\non_null" -> {
                SLExpression result = acceptExpression(args.get(0));
                JTerm t = result.getTerm();
                JTerm resTerm = tb.not(tb.equals(t, tb.NULL()));
                if (!(t.sort() instanceof ArraySort)) {
                    raiseError(e, "\\nonnullelements may only be applied to arrays");
                }
                LogicVariable i = new LogicVariable(new Name("i"),
                    javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT).getSort());
                JTerm range = tb.and(tb.leq(tb.zero(), tb.var(i)),
                    tb.lt(tb.var(i), tb.dotLength(t)));
                JTerm body = tb.not(tb.equals(tb.dotArr(t, tb.var(i)), tb.NULL()));
                body = tb.imp(range, body);
                return new SLExpression(tb.and(resTerm, tb.all(i, body)));
            }
            case "\\fresh" -> {
                ImmutableList<SLExpression> list = translateArguments(args);
                return termFactory.fresh(list, atPres);
            }
            case "\\reach" -> {
                SLExpression s = acceptExpression(args.get(0));
                JTerm t = termFactory.createStoreRef(s);
                SLExpression e1 = acceptExpression(args.get(1));
                SLExpression e2 = acceptExpression(args.get(2));
                SLExpression e3 = args.size() >= 4 ? acceptExpression(args.get(3)) : null;
                return termFactory.reach(t, e1, e2, e3);
            }
            case "\\reachLocs" -> {
                JTerm t = termFactory.createStoreRef(acceptExpression(args.get(0)));
                SLExpression e1 = acceptExpression(args.get(1));
                SLExpression e2 = args.size() >= 3 ? acceptExpression(args.get(2)) : null;
                return termFactory.reachLocs(t, e1, e2, e2);
            }
            case "\\not_modified" -> {
                SLExpression s = acceptExpression(args.get(0));
                JTerm ref = termFactory.createStoreRef(s);
                JTerm a = termFactory.notModified(atPres == null ? null
                        : atPres.get(getBaseHeap()),
                    new SLExpression(ref));
                return a == null ? new SLExpression(tb.tt()) : new SLExpression(a);
            }
            case "\\not_assigned" -> {
                return termFactory.createSkolemExprBool(name);
            }
            case "\\singleton" -> {
                SLExpression result = acceptExpression(args.get(0));
                try {
                    JTerm t = result.getTerm();
                    final JTerm objTerm = t.sub(1);
                    final JTerm fieldTerm = t.sub(2);
                    return new SLExpression(tb.singleton(objTerm, fieldTerm));
                } catch (IndexOutOfBoundsException ex) {
                    raiseError(e, "The given expression %s is not a valid reference.", result);
                    return null;
                }
            }
            case "\\locset", "\\storeref" -> {
                if (args.isEmpty()) {
                    return new SLExpression(termFactory.createLocSet(ImmutableList.nil()));
                }
                JTerm t = translateStoreRefUnion(args);
                return new SLExpression(t,
                    javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
            }
            case "\\set_union" -> {
                JTerm t = translateStoreRefUnion(args);
                return termFactory.createUnion(javaInfo, t);
            }
            case "\\intersect" -> {
                ImmutableList<JTerm> list = ImmutableList.nil();
                for (Expression arg : args) {
                    list = list.append(termFactory.createStoreRef(acceptExpression(arg)));
                }
                return termFactory.createIntersect(tb.intersect(list), javaInfo);
            }
            case "\\set_minus" -> {
                JTerm t = termFactory.createStoreRef(acceptExpression(args.get(0)));
                JTerm t2 = termFactory.createStoreRef(acceptExpression(args.get(1)));
                return new SLExpression(tb.setMinus(t, t2),
                    javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
            }
            case "\\all_fields" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                if (!e1.isTerm()
                        || !e1.getTerm().sort().extendsTrans(javaInfo.objectSort())) {
                    raiseError(e, "Invalid argument to \\allFields: " + e1);
                }
                return new SLExpression(tb.allFields(e1.getTerm()),
                    javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
            }
            case "\\all_objects" -> {
                JTerm t = termFactory.createStoreRef(acceptExpression(args.get(0)));
                return new SLExpression(tb.allObjects(t.sub(1)),
                    javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
            }
            case "\\disjoint" -> {
                ImmutableList<JTerm> list = ImmutableList.nil();
                for (Expression arg : args) {
                    list = list.append(termFactory.createStoreRef(acceptExpression(arg)));
                }
                return termFactory.createPairwiseDisjoint(list);
            }
            case "\\subset" -> {
                JTerm t = termFactory.createStoreRef(acceptExpression(args.get(0)));
                JTerm t2 = termFactory.createStoreRef(acceptExpression(args.get(1)));
                return new SLExpression(tb.subset(t, t2));
            }
            case "\\new_elems_fresh" -> {
                JTerm t = termFactory.createStoreRef(acceptExpression(args.get(0)));
                return new SLExpression(tb.subset(t, tb.union(convertToOld(t),
                    tb.freshLocs(atPres == null ? null : atPres.get(getBaseHeap())))));
            }
            case "\\string_equal" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                SLExpression e2 = acceptExpression(args.get(1));
                Function strContent =
                    services.getNamespaces().functions().lookup(CharListLDT.STRINGCONTENT_NAME);
                if (strContent == null) {
                    raiseError(e, "strings used in spec, but string content function not found");
                }
                return new SLExpression(tb.equals(tb.func(strContent, e1.getTerm()),
                    tb.func(strContent, e2.getTerm())));
            }
            case "\\invariant_for" -> {
                SLExpression result = acceptExpression(args.get(0));
                return termFactory.invFor(result);
            }
            case "\\invariant_free_for" -> {
                SLExpression result = acceptExpression(args.get(0));
                return termFactory.invFreeFor(result);
            }
            case "\\static_invariant_for" -> {
                return termFactory.staticInfFor(resolveTypeFromExpression(args.get(0)));
            }
            case "\\static_invariant_free_for" -> {
                return termFactory.staticInfFreeFor(resolveTypeFromExpression(args.get(0)));
            }
            case "\\is_initialized" -> {
                KeYJavaType typ = resolveTypeFromExpression(args.get(0));
                JTerm resTerm = tb.equals(
                    tb.var(javaInfo.getAttribute(PipelineConstants.IMPLICIT_CLASS_INITIALIZED,
                        typ)),
                    tb.TRUE());
                return new SLExpression(resTerm);
            }
            case "\\type" -> {
                return new SLExpression(resolveTypeFromExpression(args.get(0)));
            }
            case "\\typeof" -> {
                SLExpression result = acceptExpression(args.get(0));
                return new SLExpression(result.getTerm(), result.getType(), false);
            }
            case "\\transactionUpdated" -> {
                return lookupIdentifier("$transactionConditionallyUpdated",
                    acceptExpression(args.get(0)), null, e);
            }
            case "\\duration" -> {
                raiseError(e, "The \\duration function is not supported");
                return null;
            }
            case "\\space" -> {
                raiseError(e, "The \\space function is not supported");
                return null;
            }
            case "\\working_space" -> {
                raiseError(e, "The \\working_space function is not supported");
                return null;
            }
            case "\\elemtype" -> {
                raiseError(e, "The \\elemtype function is not supported");
                return null;
            }
            case "\\seq", "\\seq_singleton", "\\seq_create" -> {
                ImmutableList<SLExpression> list = translateArguments(args);
                if (list.isEmpty()) {
                    return new SLExpression(tb.seqEmpty());
                }
                return termFactory.seqConst(list);
            }
            case "\\seq_sub" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                SLExpression e2 = acceptExpression(args.get(1));
                SLExpression e3 = acceptExpression(args.get(2));
                return new SLExpression(
                    tb.seqSub(e1.getTerm(), e2.getTerm(), e3.getTerm()));
            }
            case "\\seq_reverse" -> {
                return new SLExpression(tb.seqReverse(acceptExpression(args.get(0)).getTerm()));
            }
            case "\\seq_upd", "\\seq_replace" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                SLExpression e2 = acceptExpression(args.get(1));
                SLExpression e3 = acceptExpression(args.get(2));
                return termFactory.seqUpd(e1.getTerm(), e2.getTerm(), e3.getTerm());
            }
            case "\\seq_concat" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                SLExpression e2 = acceptExpression(args.get(1));
                return termFactory.seqConcat(e1.getTerm(), e2.getTerm());
            }
            case "\\seq_get" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                SLExpression e2 = acceptExpression(args.get(1));
                return termFactory.seqGet(e1.getTerm(), e2.getTerm());
            }
            case "\\seq_indexOf" -> {
                SLExpression e1 = acceptExpression(args.get(0));
                SLExpression e2 = acceptExpression(args.get(1));
                return termFactory.createIndexOf(e1.getTerm(), e2.getTerm());
            }
            case "\\map_empty" -> {
                return termFactory.translateMapExpressionToJDL(name, null, services);
            }
            case "\\seq_2_map" -> {
                ImmutableList<SLExpression> list = translateArguments(args);
                return termFactory.translateMapExpressionToJDL(name, list, services);
            }
            default -> {
                if (JmlTermFactory.jml2jdl.containsKey(name)) {
                    ImmutableList<SLExpression> list = translateArguments(args);
                    return termFactory.translateMapExpressionToJDL(name, list, services);
                }
                if (name.startsWith("\\fp_")) {
                    SLExpression argument = acceptExpression(args.get(0));
                    LDT ldt = services.getTypeConverter().getLDTFor(argument.getTerm().sort());
                    if (ldt == null) {
                        raiseError(e, "LDT for %s cannot be found.", argument.getTerm().sort());
                    }
                    Function op = ldt.getFunctionFor(name.substring(4), services);
                    if (op == null) {
                        raiseError(e, "The operation %s has no function in %s.", name, ldt.name());
                    }
                    return new SLExpression(tb.func(op, argument.getTerm()));
                }
                if (name.startsWith("\\dl_")) {
                    ImmutableList<SLExpression> list = translateArguments(args);
                    return termFactory.dlKeyword(name, list);
                }
                if (name.equals("\\array2seq")) {
                    ImmutableList<SLExpression> list = translateArguments(args);
                    return termFactory.translateToJDLTerm("array2seq", list);
                }
                return null;
            }
        }
    }

    private interface TermTransformer {
        JTerm apply(JTerm term);
    }

    private SLExpression convertResult(SLExpression result, TermTransformer transformer) {
        if (result.getType() != null) {
            return new SLExpression(transformer.apply(result.getTerm()), result.getType());
        }
        return new SLExpression(transformer.apply(result.getTerm()));
    }

    private SLExpression visitBinary(BinaryExpr e) {
        BinaryExpr.Operator op = e.getOperator();
        if (op == BinaryExpr.Operator.IMPLICATION) {
            List<SLExpression> operands = new ArrayList<>();
            collectImplicationOperands(e, operands);
            return applyImplicationOperands(operands);
        }
        SLExpression left = acceptExpression(e.getLeft());
        SLExpression right = acceptExpression(e.getRight());
        return applyBinaryOperator(op, e, left, right);
    }

    private SLExpression applyBinaryOperator(BinaryExpr.Operator op, Node node,
            SLExpression left, SLExpression right) {
        switch (op) {
            case EQUIVALENCE:
                return termFactory.equivalence(left, right);
            case ANTIVALENCE:
                return termFactory.antivalence(left, right);
            case IMPLICATION:
                return applyImplicationOperands(List.of(left, right));
            case RIMPLICATION:
                return new SLExpression(tb.imp(tb.convertToFormula(right.getTerm()),
                    tb.convertToFormula(left.getTerm())));
            case AND:
                return new SLExpression(tb.andSC(tb.convertToFormula(left.getTerm()),
                    tb.convertToFormula(right.getTerm())));
            case OR:
                return new SLExpression(tb.orSC(tb.convertToFormula(left.getTerm()),
                    tb.convertToFormula(right.getTerm())));
            case EQUALS, NOT_EQUALS: {
                String img = op == BinaryExpr.Operator.EQUALS ? "==" : "!=";
                SLExpression floatResult = floatEqualityExpr(img, left, right);
                if (floatResult != null) {
                    return floatResult;
                }
                if (right.isType() && !left.isType()) {
                    Function ssortFunc = sortLDT.getSsort(right.getType().getSort(), services);
                    right = new SLExpression(tb.func(ssortFunc));
                }
                return img.equals("==") ? termFactory.eq(left, right)
                        : termFactory.neq(left, right);
            }
            case LESS, LESS_EQUALS, GREATER, GREATER_EQUALS: {
                JMLOperator jop = switch (op) {
                    case LESS -> LT;
                    case LESS_EQUALS -> LTE;
                    case GREATER -> GT;
                    case GREATER_EQUALS -> GTE;
                    default -> throw new IllegalStateException();
                };
                return binary(jop, node, left, right);
            }
            case PLUS, MINUS, MULTIPLY, DIVIDE, REMAINDER: {
                JMLOperator jop = switch (op) {
                    case PLUS -> ADD;
                    case MINUS -> SUBTRACT;
                    case MULTIPLY -> MULT;
                    case DIVIDE -> DIVISION;
                    case REMAINDER -> MODULO;
                    default -> throw new IllegalStateException();
                };
                return binary(jop, node, left, right);
            }
            case BINARY_AND, BINARY_OR, XOR: {
                JMLOperator jop = switch (op) {
                    case BINARY_AND -> BITWISE_AND;
                    case BINARY_OR -> BITWISE_OR;
                    case XOR -> BITWISE_XOR;
                    default -> throw new IllegalStateException();
                };
                return binary(jop, node, left, right);
            }
            case LEFT_SHIFT, SIGNED_RIGHT_SHIFT, UNSIGNED_RIGHT_SHIFT: {
                JMLOperator jop = switch (op) {
                    case LEFT_SHIFT -> SHIFT_LEFT;
                    case SIGNED_RIGHT_SHIFT -> SHIFT_RIGHT;
                    case UNSIGNED_RIGHT_SHIFT -> UNSIGNED_SHIFT_RIGHT;
                    default -> throw new IllegalStateException();
                };
                return binary(jop, node, left, right);
            }
            case RANGE:
                raiseError(node,
                    "A range expression is only allowed as an array index or quantifier domain.");
                return null;
            default:
                throw new IllegalArgumentException("Unsupported binary operator: " + op);
        }
    }

    private SLExpression applyImplicationOperands(List<SLExpression> operands) {
        SLExpression result = operands.get(operands.size() - 1);
        for (int i = operands.size() - 2; i >= 0; i--) {
            result = new SLExpression(tb.imp(
                tb.convertToFormula(operands.get(i).getTerm()),
                tb.convertToFormula(result.getTerm())));
        }
        return result;
    }

    private void collectImplicationOperands(Expression expr, List<SLExpression> out) {
        if (expr instanceof BinaryExpr b && b.getOperator() == BinaryExpr.Operator.IMPLICATION) {
            collectImplicationOperands(b.getLeft(), out);
            collectImplicationOperands(b.getRight(), out);
        } else {
            out.add(acceptExpression(expr));
        }
    }

    private SLExpression binary(JMLOperator jop, Node node, SLExpression left, SLExpression right) {
        try {
            return termFactory.binary(jop, left, right);
        } catch (RuntimeException ex) {
            raiseError(node, ex);
            return null;
        }
    }

    private SLExpression visitJmlBinary(JmlBinaryInfixExpr e) {
        String op = e.getOperator().asString();
        if ("<:".equals(op)) {
            SLExpression left = acceptExpression(e.getLeft());
            return visitSubtypeRight(e, left, e.getRight());
        }
        if ("\\subset".equals(op)) {
            JTerm t = termFactory.createStoreRef(acceptExpression(e.getLeft()));
            JTerm t2 = termFactory.createStoreRef(acceptExpression(e.getRight()));
            return new SLExpression(tb.subset(t, t2));
        }
        if ("\\union".equals(op) || "\\set_union".equals(op)) {
            JTerm l = termFactory.createStoreRef(acceptExpression(e.getLeft()));
            JTerm r = termFactory.createStoreRef(acceptExpression(e.getRight()));
            return new SLExpression(tb.union(l, r),
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
        }
        if ("\\intersect".equals(op)) {
            JTerm l = termFactory.createStoreRef(acceptExpression(e.getLeft()));
            JTerm r = termFactory.createStoreRef(acceptExpression(e.getRight()));
            return new SLExpression(tb.intersect(l, r),
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
        }
        if ("\\set_minus".equals(op)) {
            JTerm l = termFactory.createStoreRef(acceptExpression(e.getLeft()));
            JTerm r = termFactory.createStoreRef(acceptExpression(e.getRight()));
            return new SLExpression(tb.setMinus(l, r),
                javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
        }
        if ("\\infinite_union".equals(op)) {
            raiseError(e, "Unsupported operator: " + op);
        }
        raiseError(e, "Unknown binary operator: " + op);
        return null;
    }

    /**
     * Translates {@code (left <: right)}. JMLtk's grammar lets the right operand of {@code <:}
     * swallow lower-precedence operators (for example {@code a <: \type(T) ==> p} becomes
     * {@code a <: (\type(T) ==> p)}). Rebuild the parse grouping so that {@code <:} binds at
     * relational precedence as in JML.
     */
    private SLExpression visitSubtypeRight(Node node, SLExpression left, Expression right) {
        if (right instanceof BinaryExpr binary
                && isBelowOrAtSubtypePrecedence(binary.getOperator())) {
            if (binary.getOperator() == BinaryExpr.Operator.IMPLICATION) {
                List<Expression> expressions = new ArrayList<>();
                collectImplicationExpressions(right, expressions);
                List<SLExpression> values = new ArrayList<>();
                values.add(visitSubtypeRight(node, left, expressions.get(0)));
                for (int i = 1; i < expressions.size(); i++) {
                    values.add(acceptExpression(expressions.get(i)));
                }
                return applyImplicationOperands(values);
            }
            SLExpression newLeft = visitSubtypeRight(node, left, binary.getLeft());
            SLExpression rightValue = acceptExpression(binary.getRight());
            return applyBinaryOperator(binary.getOperator(), binary, newLeft, rightValue);
        }
        if (right instanceof ConditionalExpr conditional) {
            SLExpression condition = visitSubtypeRight(node, left, conditional.getCondition());
            SLExpression then = acceptExpression(conditional.getThenExpr());
            SLExpression else_ = acceptExpression(conditional.getElseExpr());
            return termFactory.ite(condition, then, else_);
        }
        SLExpression rightValue = acceptExpression(right);
        return makeSubtype(node, left, rightValue);
    }

    private static boolean isBelowOrAtSubtypePrecedence(BinaryExpr.Operator op) {
        return switch (op) {
            case EQUIVALENCE, ANTIVALENCE, IMPLICATION, RIMPLICATION, OR, AND, XOR, BINARY_OR,
                    BINARY_AND, EQUALS, NOT_EQUALS, LESS, LESS_EQUALS, GREATER, GREATER_EQUALS ->
                true;
            default -> false;
        };
    }

    private void collectImplicationExpressions(Expression expr, List<Expression> out) {
        if (expr instanceof BinaryExpr binary
                && binary.getOperator() == BinaryExpr.Operator.IMPLICATION) {
            collectImplicationExpressions(binary.getLeft(), out);
            collectImplicationExpressions(binary.getRight(), out);
        } else {
            out.add(expr);
        }
    }

    private SLExpression makeSubtype(Node node, SLExpression left, SLExpression right) {
        if (left.isType() && left.getTerm() != null && right.isType()) {
            Sort os = right.getType().getSort();
            Function ioFunc = services.getJavaDLTheory().getInstanceofSymbol(os, services);
            return new SLExpression(tb.equals(tb.func(ioFunc, left.getTerm()), tb.TRUE()));
        }
        JTerm leftSort;
        if (left.isTerm()) {
            leftSort = left.getTerm();
        } else {
            Function ssortFunc = sortLDT.getSsort(left.getType().getSort(), services);
            leftSort = tb.func(ssortFunc);
        }
        JTerm rightSort;
        if (right.isTerm()) {
            rightSort = right.getTerm();
        } else {
            Function ssortFunc = sortLDT.getSsort(right.getType().getSort(), services);
            rightSort = tb.func(ssortFunc);
        }
        return new SLExpression(tb.func(sortLDT.getSsubsort(), leftSort, rightSort));
    }

    private SLExpression visitMultiCompare(JmlMultiCompareExpr e) {
        SLExpression result = null;
        List<BinaryExpr.Operator> ops = e.getOperators();
        for (int i = 1; i < e.getExpressions().size(); i++) {
            SLExpression left = acceptExpression(e.getExpressions().get(i - 1));
            SLExpression right = acceptExpression(e.getExpressions().get(i));
            BinaryExpr.Operator op = ops.get(i - 1);
            JMLOperator jop = switch (op) {
                case LESS -> LT;
                case LESS_EQUALS -> LTE;
                case GREATER -> GT;
                case GREATER_EQUALS -> GTE;
                default -> throw new IllegalArgumentException("Unsupported comparison: " + op);
            };
            SLExpression rel = binary(jop, e, left, right);
            if (result != null) {
                result = new SLExpression(tb.and(result.getTerm(), rel.getTerm()));
            } else {
                result = rel;
            }
        }
        return result;
    }

    private SLExpression floatEqualityExpr(String img, SLExpression lhs, SLExpression rhs) {
        if (lhs.getType() == null || rhs.getType() == null) {
            return null;
        }
        Type lhsTy = lhs.getType().getJavaType();
        Type rhsTy = rhs.getType().getJavaType();
        if (rhsTy != PrimitiveType.JAVA_DOUBLE && rhsTy != PrimitiveType.JAVA_FLOAT
                && lhsTy != PrimitiveType.JAVA_DOUBLE && lhsTy != PrimitiveType.JAVA_FLOAT) {
            return null;
        }
        KeYJavaType promotedType =
            services.getTypeConverter().getPromotedType(lhs.getType(), rhs.getType());
        if (lhs.getType() != promotedType) {
            lhs = termFactory.cast(promotedType, lhs);
        }
        if (rhs.getType() != promotedType) {
            rhs = termFactory.cast(promotedType, rhs);
        }
        if (img.equals("==")) {
            return termFactory.fpEq(lhs, rhs);
        } else {
            return termFactory.fpNeq(lhs, rhs);
        }
    }

    private SLExpression visitUnary(UnaryExpr e) {
        UnaryExpr.Operator op = e.getOperator();
        switch (op) {
            case PLUS:
                return acceptExpression(e.getExpression());
            case MINUS: {
                Expression inner = e.getExpression();
                if (inner instanceof IntegerLiteralExpr lit) {
                    String text = "-" + lit.toString();
                    try {
                        Literal literal = new IntLiteral(text);
                        JTerm intLit = services.getTypeConverter().getIntegerLDT()
                                .translateLiteral(literal, services);
                        return new SLExpression(intLit,
                            javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_INT));
                    } catch (NumberFormatException ex) {
                        raiseError(e, ex);
                    }
                }
                if (inner instanceof LongLiteralExpr lit) {
                    String text = "-" + lit.toString();
                    try {
                        Literal literal = new LongLiteral(text);
                        JTerm intLit = services.getTypeConverter().getIntegerLDT()
                                .translateLiteral(literal, services);
                        return new SLExpression(intLit,
                            javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LONG));
                    } catch (NumberFormatException ex) {
                        raiseError(e, ex);
                    }
                }
                SLExpression result = acceptExpression(inner);
                if (result.isType()) {
                    raiseError(e, "Cannot build -" + result.getType().getName() + ".");
                }
                try {
                    return termFactory.unary(UNARY_MINUS, result);
                } catch (RuntimeException ex) {
                    raiseError(e, ex);
                    return null;
                }
            }
            case LOGICAL_COMPLEMENT: {
                SLExpression sl = acceptExpression(e.getExpression());
                if (sl.isType()) {
                    raiseError(e, "Cannot negate type " + sl.getType().getName() + ".");
                }
                JTerm t = sl.getTerm();
                if (t.sort() == JavaDLTheory.FORMULA) {
                    return new SLExpression(tb.not(t));
                } else if (t.sort() == booleanLDT.targetSort()) {
                    return new SLExpression(tb.not(tb.equals(t, tb.TRUE())));
                } else {
                    raiseError(e, "Wrong type in not-expression: " + t);
                }
                return null;
            }
            case BITWISE_COMPLEMENT: {
                SLExpression sl = acceptExpression(e.getExpression());
                if (sl.isType()) {
                    raiseError(e, "Cannot negate type " + sl.getType().getName() + ".");
                }
                try {
                    return termFactory.unary(BITWISE_NEGATE, sl);
                } catch (RuntimeException ex) {
                    raiseError(e, ex);
                    return null;
                }
            }
            default:
                throw new IllegalArgumentException("Unsupported unary operator: " + op);
        }
    }

    private SLExpression visitQuantified(JmlQuantifiedExpr e) {
        final String binder = e.getBinder().jmlSymbol();
        NodeList<VariableDeclarator> variables = e.getVariables();
        KeYJavaType declsType = null;
        ImmutableList<LogicVariable> lvars = ImmutableList.nil();
        resolverManager.pushLocalVariablesNamespace();
        for (VariableDeclarator variable : variables) {
            KeYJavaType varType = resolveType(variable.getType());
            if (declsType == null) {
                declsType = varType;
            }
            LogicVariable lv = new LogicVariable(new Name(variable.getNameAsString()),
                varType.getSort());
            lvars = lvars.append(lv);
        }
        if (declsType == null) {
            raiseError(e, "Quantifier without bound variables");
        }
        resolverManager.putIntoTopLocalVariablesNamespace(lvars, declsType);
        NodeList<Expression> exprs = e.getExpressions();
        try {
            return switch (binder) {
                case "\\forall", "\\exists", "\\sum", "\\product", "\\num_of", "\\min", "\\max" -> {
                    JTerm guard = tb.tt();
                    SLExpression bodyExpr;
                    if (exprs.size() >= 2) {
                        guard = tb.convertToFormula(acceptExpression(exprs.get(0)).getTerm());
                        bodyExpr = acceptExpression(exprs.get(exprs.size() - 1));
                    } else {
                        bodyExpr = acceptExpression(exprs.get(0));
                    }
                    boolean nullable = false;
                    yield switch (binder) {
                        case "\\forall" -> termFactory.forall(guard, bodyExpr.getTerm(), declsType,
                            lvars, nullable, bodyExpr.getType());
                        case "\\exists" -> termFactory.exists(guard, bodyExpr.getTerm(), declsType,
                            lvars, nullable, bodyExpr.getType());
                        case "\\min" -> termFactory.quantifiedMin(guard, bodyExpr.getTerm(),
                            declsType, nullable, lvars);
                        case "\\max" -> termFactory.quantifiedMax(guard, bodyExpr.getTerm(),
                            declsType, nullable, lvars);
                        case "\\num_of" -> {
                            KeYJavaType kjtInt = services.getTypeConverter()
                                    .getKeYJavaType(PrimitiveType.JAVA_BIGINT);
                            yield termFactory.quantifiedNumOf(guard, bodyExpr.getTerm(), declsType,
                                nullable, lvars, kjtInt);
                        }
                        case "\\sum" -> termFactory.quantifiedSum(declsType, nullable, lvars,
                            guard, bodyExpr.getTerm(), bodyExpr.getType());
                        case "\\product" -> termFactory.quantifiedProduct(declsType, nullable,
                            lvars, guard, bodyExpr.getTerm(), bodyExpr.getType());
                        default -> throw new IllegalStateException();
                    };
                }
                case "\\bsum" -> {
                    SLExpression a = acceptExpression(exprs.get(0));
                    SLExpression b = acceptExpression(exprs.get(1));
                    SLExpression t = acceptExpression(exprs.get(exprs.size() - 1));
                    yield termFactory.bsum(a, b, t, declsType, lvars);
                }
                case "\\seq_def" -> {
                    SLExpression a = acceptExpression(exprs.get(0));
                    SLExpression b = acceptExpression(exprs.get(1));
                    SLExpression t = acceptExpression(exprs.get(2));
                    yield termFactory.createSeqDef(a, b, t, declsType, lvars);
                }
                case "\\infinite_union" -> {
                    SLExpression guard = exprs.size() >= 2 ? acceptExpression(exprs.get(0)) : null;
                    SLExpression ref = acceptExpression(exprs.get(exprs.size() - 1));
                    JTerm t = termFactory.createStoreRef(ref);
                    yield termFactory.createUnionF(false, new Pair<>(declsType, lvars), t,
                        guard == null ? tb.tt() : guard.getTerm());
                }
                default -> {
                    raiseError(e, "Unsupported quantifier binder: " + binder);
                    yield null;
                }
            };
        } finally {
            resolverManager.popLocalVariablesNamespace();
        }
    }

    private SLExpression visitLet(JmlLetExpr e) {
        resolverManager.pushLocalVariablesNamespace();
        List<Pair<LogicVariable, JTerm>> substList = new ArrayList<>();
        for (VariableDeclarator var : e.getVariables().getVariables()) {
            String name = var.getNameAsString();
            SLExpression init = acceptExpression(var.getInitializer().orElseThrow());
            JTerm term = init.getTerm();
            LogicVariable lv = new LogicVariable(new Name(name), term.sort());
            resolverManager.putIntoTopLocalVariablesNamespace(ImmutableList.of(lv),
                javaInfo.getKeYJavaType(term.sort()));
            substList.add(new Pair<>(lv, term));
        }
        SLExpression body = acceptExpression(e.getBody());
        JTerm result = body.getTerm();
        for (Pair<LogicVariable, JTerm> p : substList.reversed()) {
            result = tb.subst(p.first, p.second, result);
        }
        resolverManager.popLocalVariablesNamespace();
        return new SLExpression(result);
    }

    private SLExpression visitLabelExpr(JmlLabelExpr e) {
        if (e.getKind() == JmlLabelExpr.Kind.POSITIVE
                || e.getKind() == JmlLabelExpr.Kind.NEGATIVE) {
            exc.addIgnoreWarning(e.getKind() + "\\lbl", e);
        }
        return acceptExpression(e.getExpression());
    }

    private SLExpression visitSetComprehension(JmlSetComprehensionExpr e) {
        VariableDeclarator binding = e.getBinding();
        KeYJavaType type = resolveType(binding.getType());
        LogicVariable lv = new LogicVariable(new Name(binding.getNameAsString()), type.getSort());
        resolverManager.pushLocalVariablesNamespace();
        resolverManager.putIntoTopLocalVariablesNamespace(ImmutableList.of(lv), type);
        SLExpression pred = acceptExpression(e.getPredicate());
        resolverManager.popLocalVariablesNamespace();
        // represented as set comprehension locset? KeY supports locset set comprehension in tb
        return new SLExpression(tb.setComprehension(new LogicVariable[] { lv }, pred.getTerm(),
            tb.var(lv), tb.var(lv)));
    }

    // -------------------------------------------------------------------------
    // clauses / class-level declarations
    // -------------------------------------------------------------------------

    private Object translateDepends(JmlClassAccessibleDeclaration decl) {
        SLExpression lhs = acceptExpression(decl.getVariable());
        JTerm rhs = translateStoreRefUnion(decl.getExpressions());
        SLExpression mby = decl.getMeasuredBy().map(this::acceptExpression).orElse(null);
        try {
            return termFactory.depends(lhs, rhs, mby);
        } catch (Exception e) {
            return termFactory.depends(new SLExpression(rhs), lhs.getTerm(), mby);
        }
    }

    private Pair<IObserverFunction, JTerm> translateRepresents(JmlRepresentsDeclaration decl) {
        SLExpression lhs = acceptExpression(decl.getExpr());
        // JmlRepresentsDeclaration has either (id = expr) or expression only; inspect AST
        // shape via getters: the target model field is the declared name, rhs expression is expr.
        // KeY's old represents_clause handled lhs expression (field observer) and rhs.
        // JMLtk stores the lhs in getName() for `represents x = expr;` and expr holds rhs.
        if (decl.getName() != null) {
            String fieldName = decl.getName().asString();
            SLExpression target = lookupIdentifier(fieldName, null, null, decl);
            if (target == null) {
                raiseError(decl, "Represents clause with unexpected lhs: " + fieldName);
            }
            SLExpression rhs = acceptExpression(decl.getExpr());
            if (isSuchThat(decl)) {
                return finishRepresentsSuchThat(target, rhs, decl);
            }
            return finishRepresents(target, rhs, decl);
        }
        // Fallback: old-style `represents lhs = rhs` stored both in expr? Use expression builder.
        JTerm rhs = acceptExpression(decl.getExpr()).getTerm();
        raiseError(decl, "Represents clause with unexpected lhs: " + decl.getExpr());
        return null;
    }

    /** JMLtk has no node for {@code \such_that}, it is only visible in the tokens. */
    private static boolean isSuchThat(JmlRepresentsDeclaration decl) {
        for (JavaToken token : decl.getTokenRange().orElseThrow()) {
            if (token.getText().equals("\\such_that")) {
                return true;
            }
        }
        return false;
    }

    private void checkRepresentsLhs(SLExpression lhs, Node node) {
        if (!lhs.isTerm() || !(lhs.getTerm().op() instanceof ObserverFunction)
                || lhs.getTerm().sub(0).op() != heapLDT.getHeap()) {
            raiseError(node, "Represents clause with unexpected lhs: " + lhs);
        } else if (selfVar != null && ((ObserverFunction) lhs.getTerm().op()).isStatic()) {
            raiseError(node, "Represents clauses for static model fields must be static.");
        }
    }

    private Pair<IObserverFunction, JTerm> finishRepresentsSuchThat(SLExpression lhs,
            SLExpression predicate, Node node) {
        checkRepresentsLhs(lhs, node);
        return termFactory.represents(lhs, tb.convertToFormula(predicate.getTerm()));
    }

    private Pair<IObserverFunction, JTerm> finishRepresents(SLExpression lhs, SLExpression rhs,
            Node node) {
        boolean representsClauseLhsIsLocSet = lhs.getTerm().sort().equals(locSetLDT.targetSort());
        checkRepresentsLhs(lhs, node);
        JTerm t;
        if (!representsClauseLhsIsLocSet) {
            JTerm rhsTerm = rhs.getTerm();
            if (rhsTerm.sort() == JavaDLTheory.FORMULA) {
                rhsTerm = tb.ife(rhsTerm, tb.TRUE(), tb.FALSE());
            }
            t = tb.equals(lhs.getTerm(), rhsTerm);
        } else {
            t = tb.equals(lhs.getTerm(), rhs.getTerm());
        }
        return termFactory.represents(lhs, t);
    }

    private SLExpression interpretModelMethod(
            com.github.javaparser.ast.body.MethodDeclaration method) {
        if (method.getBody().isEmpty()) {
            return new SLExpression(tb.tt());
        }
        ImmutableList<SLExpression> params = ImmutableList.nil();
        for (Parameter p : method.getParameters()) {
            SLExpression resolved = lookupIdentifier(p.getNameAsString(), null, null, p);
            if (resolved == null) {
                KeYJavaType type = resolveType(p.getType());
                LogicVariable lv = new LogicVariable(new Name(p.getNameAsString()), type.getSort());
                resolverManager.putIntoTopLocalVariablesNamespace(ImmutableList.of(lv), type);
                resolved = new SLExpression(tb.var(lv), type);
            }
            params = params.append(resolved);
        }
        SLExpression body = translateModelBody(method.getBody().get());
        SLParameters paramsWithHeap = getSlParametersWithHeap(params);
        SLExpression apply =
            lookupIdentifier(method.getNameAsString(), null, paramsWithHeap, method);
        if (apply == null) {
            raiseError(method, "Model method " + method.getNameAsString() + " not found");
        }
        var forbiddenHeapVar = services.getTypeConverter().getHeapLDT().getHeap();
        boolean applyContainsHeap = TermUtil.contains(apply.getTerm(), forbiddenHeapVar);
        boolean bodyContainsHeap = TermUtil.contains(body.getTerm(), forbiddenHeapVar);
        if (!applyContainsHeap && bodyContainsHeap) {
            raiseError(method, "Heap used in a `no_state` method.");
        }
        return termFactory.eq(apply, body);
    }

    private SLExpression translateModelBody(com.github.javaparser.ast.stmt.BlockStmt block) {
        resolverManager.pushLocalVariablesNamespace();
        List<Pair<LogicVariable, JTerm>> substList = new ArrayList<>();
        SLExpression result = null;
        try {
            for (com.github.javaparser.ast.stmt.Statement stmt : block.getStatements()) {
                if (stmt instanceof com.github.javaparser.ast.stmt.ExpressionStmt exprStmt) {
                    Expression expression = exprStmt.getExpression();
                    if (expression instanceof VariableDeclarationExpr decl) {
                        for (VariableDeclarator var : decl.getVariables()) {
                            JTerm init = var.getInitializer()
                                    .map(e -> acceptExpression(e).getTerm())
                                    .orElseThrow(() -> new IllegalArgumentException(
                                        "Model method local variable " + var.getNameAsString()
                                            + " without initializer"));
                            LogicVariable lv = new LogicVariable(
                                new Name(var.getNameAsString()), init.sort());
                            resolverManager.putIntoTopLocalVariablesNamespace(
                                ImmutableList.of(lv), javaInfo.getKeYJavaType(init.sort()));
                            substList.add(new Pair<>(lv, init));
                        }
                        continue;
                    }
                    if (expression instanceof AssignExpr assign
                            && assign.getOperator() == AssignExpr.Operator.ASSIGN
                            && assign.getTarget() instanceof NameExpr target) {
                        JTerm value = acceptExpression(assign.getValue()).getTerm();
                        Optional<Pair<LogicVariable, JTerm>> existing = substList.stream()
                                .filter(p -> p.first.name().toString()
                                        .equals(target.getNameAsString()))
                                .findFirst();
                        LogicVariable lv;
                        if (existing.isPresent()) {
                            lv = existing.get().first;
                            if (!value.sort().extendsTrans(lv.sort())) {
                                raiseError(assign,
                                    "BinaryAssignment to variable " + target.getNameAsString()
                                        + " with incompatible type.");
                            }
                        } else {
                            lv = new LogicVariable(new Name(target.getNameAsString()),
                                value.sort());
                            resolverManager.putIntoTopLocalVariablesNamespace(
                                ImmutableList.of(lv), javaInfo.getKeYJavaType(value.sort()));
                        }
                        substList.add(new Pair<>(lv, value));
                        continue;
                    }
                }
                result = translateModelStatement(stmt);
            }
        } finally {
            resolverManager.popLocalVariablesNamespace();
        }
        if (result == null) {
            return new SLExpression(tb.tt());
        }
        JTerm term = result.getTerm();
        for (Pair<LogicVariable, JTerm> lv : substList.reversed()) {
            term = tb.subst(lv.first, lv.second, term);
        }
        return new SLExpression(term);
    }

    private SLExpression translateModelStatement(com.github.javaparser.ast.stmt.Statement stmt) {
        if (stmt instanceof com.github.javaparser.ast.stmt.ReturnStmt ret) {
            return acceptExpression(ret.getExpression().orElseThrow());
        }
        if (stmt instanceof com.github.javaparser.ast.stmt.BlockStmt block) {
            return translateModelBody(block);
        }
        if (stmt instanceof com.github.javaparser.ast.stmt.IfStmt ifs) {
            SLExpression cond = acceptExpression(ifs.getCondition());
            SLExpression then = translateModelStatement(ifs.getThenStmt());
            SLExpression elze = translateModelStatement(ifs.getElseStmt().orElseThrow());
            return new SLExpression(tb.ife(cond.getTerm(), then.getTerm(), elze.getTerm()));
        }
        throw new IllegalArgumentException("Unsupported model method statement: " + stmt);
    }

    private Object translateMergePoint(JmlMergePointStmt mergePoint) {
        String latticeType = mergePoint.getLattice()
                .map(StringLiteralExpr::asString).orElse(null);
        if (latticeType == null || mergePoint.getPredicateVariable().isEmpty()
                || mergePoint.getPredicates().isEmpty()) {
            raiseError(mergePoint, "Merge point without parameterization");
        }
        Parameter parameter = mergePoint.getPredicateVariable().get();
        KeYJavaType phType = resolveType(parameter.getType());
        LocationVariable placeholder = new LocationVariable(
            new ProgramElementName(parameter.getNameAsString()), new TypeRef(phType));
        resolverManager.putIntoTopLocalVariablesNamespace(placeholder);
        ImmutableList<JTerm> preds = ImmutableList.nil();
        for (Expression p : mergePoint.getPredicates().get()) {
            preds = preds.append(acceptExpression(p).getTerm());
        }
        return new MergeParamsSpec(latticeType, placeholder, preds);
    }

    // -------------------------------------------------------------------------
    // helpers
    // -------------------------------------------------------------------------

    private JTerm translateStoreRefUnion(NodeList<Expression> expressions) {
        if (expressions.isEmpty()) {
            return tb.union(ImmutableList.nil());
        }
        if (expressions.size() == 1) {
            return translateStoreRef(expressions.get(0));
        }
        ImmutableList<JTerm> terms = ImmutableList.nil();
        for (Expression expr : expressions) {
            terms = terms.append(translateStoreRef(expr));
        }
        return tb.union(terms);
    }

    private JTerm translateStoreRef(Expression expression) {
        if (isSpecialLocsetName(expression, "\\nothing")) {
            return tb.empty();
        }
        if (isSpecialLocsetName(expression, "\\everything")
                || isSpecialLocsetName(expression, "\\not_specified")) {
            return tb.createdLocs();
        }
        if (isSpecialLocsetName(expression, "\\strictly_nothing")) {
            return tb.strictlyNothing();
        }
        return termFactory.createStoreRef(acceptExpression(expression));
    }

    private boolean isSpecialLocsetName(Expression expression, String name) {
        return expression instanceof NameExpr n && n.getNameAsString().equals(name);
    }

    private ImmutableList<SLExpression> translateArguments(NodeList<Expression> args) {
        ImmutableList<SLExpression> result = ImmutableList.nil();
        for (Expression arg : args) {
            result = result.append(acceptExpression(arg));
        }
        return result;
    }

    private SLParameters getSlParametersWithHeap(ImmutableList<SLExpression> params) {
        ImmutableList<SLExpression> preHeapParams = ImmutableList.nil();
        for (LocationVariable heap : HeapContext.getModifiableHeaps(services, false)) {
            JTerm p;
            if (atPres == null || atPres.get(heap) == null) {
                p = tb.var(heap);
            } else {
                p = atPres.get(heap);
            }
            preHeapParams = preHeapParams.append(new SLExpression(p));
        }
        params = preHeapParams.append(params);
        return new SLParameters(params);
    }

    private String createSignatureString(ImmutableList<SLExpression> signature) {
        if (signature == null || signature.isEmpty()) {
            return "";
        }
        return String.join(", ", signature
                .map(SLExpression::getType)
                .filter(Objects::nonNull)
                .map(KeYJavaType::getFullName));
    }

    private SLExpression lookupIdentifier(String lookupName, SLExpression receiver,
            SLParameters params, Node node) {
        exc.updatePosition(node);
        SLExpression result = null;
        try {
            result = resolverManager.resolve(receiver, lookupName, params);
        } catch (SLTranslationException | ClassCastException ignored) {
            // no type name found maybe package?
        }
        if (result != null) {
            return result;
        }
        if (receiver != null && params == null) {
            raiseError(node, format("Identifier %s not found: %s", lookupName, lookupName));
        }
        return null;
    }

    private String qualifiedName(Expression expr) {
        if (expr instanceof NameExpr n) {
            return n.getNameAsString();
        }
        if (expr instanceof FieldAccessExpr f) {
            return qualifiedName(f.getScope()) + "." + f.getNameAsString();
        }
        if (expr instanceof ThisExpr) {
            return "this";
        }
        if (expr instanceof SuperExpr) {
            return "super";
        }
        return expr.toString();
    }

    private KeYJavaType resolveTypeFromExpression(Expression expr) {
        if (expr instanceof JmlTypeExpr t) {
            return resolveType(t.getType());
        }
        if (expr instanceof NameExpr || expr instanceof FieldAccessExpr) {
            return resolveTypeName(qualifiedName(expr), expr);
        }
        if (expr instanceof TypeExpr t) {
            return resolveType(t.getType());
        }
        raiseError(expr, "Expected a type, got: " + expr);
        return null;
    }

    private KeYJavaType resolveType(com.github.javaparser.ast.type.Type type) {
        if (type instanceof JmlLogicType logic) {
            return switch (logic.getType()) {
                case SEQ -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_SEQ);
                case BIGINT -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_BIGINT);
                case BIGFLOAT -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_REAL);
                case SET -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET);
                case MAP -> resolveTypeName("\\map", type);
            };
        }
        if (type instanceof com.github.javaparser.ast.type.PrimitiveType pt) {
            Primitive p = pt.getType();
            return switch (p) {
                case BOOLEAN -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_BOOLEAN);
                case BYTE -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_BYTE);
                case SHORT -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_SHORT);
                case INT -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_INT);
                case LONG -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LONG);
                case CHAR -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_CHAR);
                case FLOAT -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_FLOAT);
                case DOUBLE -> javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_DOUBLE);
            };
        }
        if (type instanceof com.github.javaparser.ast.type.ArrayType arrayType) {
            final KeYJavaType component = resolveType(arrayType.getComponentType());
            String baseName = component.getFullName();
            if (component.getJavaType() instanceof ArrayType array) {
                baseName = array.getAlternativeNameRepresentation();
            }
            final String arrayName = baseName + "[]".repeat(arrayType.getArrayLevel());
            KeYJavaType result = javaInfo.getKeYJavaType(arrayName);
            if (result == null) {
                try {
                    javaInfo.readJavaBlock("{" + arrayName + " k;}");
                    result = javaInfo.getKeYJavaType(arrayName);
                } catch (Exception ignored) {
                    // fall through
                }
            }
            if (result == null) {
                raiseError(type, "Type " + arrayName + " not found.");
            }
            return result;
        }
        String name = type.asString();
        return resolveTypeName(name, type);
    }

    private KeYJavaType resolveTypeName(String fullName, Node node) {
        KeYJavaType t =
            containerType == null ? null : javaInfo.getTypeByClassName(fullName, containerType);
        if (t == null) {
            t = javaInfo.getKeYJavaType(fullName);
        }
        if (t == null) {
            try {
                SLExpression resolved = resolverManager.resolve(null, fullName, null);
                if (resolved != null) {
                    t = resolved.getType();
                }
            } catch (Exception ignored) {
                // fall through
            }
        }
        if (t == null) {
            try {
                javaInfo.readJavaBlock("{" + fullName + " k;}");
                t = javaInfo.getKeYJavaType(fullName);
            } catch (Exception ignored) {
                // fall through
            }
        }
        if (t == null) {
            raiseError(node, "Type " + fullName + " not found.");
        }
        return t;
    }

    private LocationVariable getBaseHeap() {
        return heapLDT.getHeap();
    }

    private LocationVariable getSavedHeap() {
        return heapLDT.getSavedHeap();
    }

    private LocationVariable getPermissionHeap() {
        return heapLDT.getPermissionHeap();
    }

    private JTerm convertToOld(final JTerm term) {
        assert atPres != null && atPres.get(getBaseHeap()) != null;
        Map<JTerm, JTerm> map = new LinkedHashMap<>();
        for (LocationVariable var : atPres.keySet()) {
            JTerm varAtPre = atPres.get(var);
            if (varAtPre != null) {
                map.put(tb.var(var), varAtPre);
            }
        }
        return new OpReplacer(map, tb.tf()).replace(term);
    }

    private JTerm convertToBefore(final JTerm term) {
        assert atBefores != null && atBefores.get(getBaseHeap()) != null;
        Map<JTerm, JTerm> map = new LinkedHashMap<>();
        for (LocationVariable var : atBefores.keySet()) {
            JTerm varAtPre = atBefores.get(var);
            if (varAtPre != null) {
                map.put(tb.var(var), varAtPre);
            }
        }
        return new OpReplacer(map, tb.tf()).replace(term);
    }

    private JTerm convertToBackup(JTerm term) {
        assert atPres != null && atPres.get(getSavedHeap()) != null;
        Map<JTerm, JTerm> map = new LinkedHashMap<>();
        map.put(tb.var(getBaseHeap()), tb.var(getSavedHeap()));
        if (atPres.get(getBaseHeap()) != null) {
            map.put(atPres.get(getBaseHeap()), atPres.get(getSavedHeap()));
        }
        return new OpReplacer(map, tb.tf()).replace(term);
    }

    private JTerm convertToPermission(JTerm term, Node node) {
        LocationVariable permissionHeap = getPermissionHeap();
        if (permissionHeap == null) {
            raiseError(node, "\\permission expression used in a non-permission"
                + " context and permissions not enabled.");
        }
        if (!(term.op() instanceof ParametricFunctionInstance pfi)
                || pfi.getBase() != services.getTypeConverter().getHeapLDT().getSelect()) {
            raiseError(node, "\\permission expression used with non store-ref expression.");
        }
        return tb.select(services.getTypeConverter().getPermissionLDT().targetSort(),
            tb.var(permissionHeap), term.sub(1), term.sub(2));
    }

    public List<PositionedString> getWarnings() {
        return exc.getWarnings();
    }

    private static void raiseError(Node node, Exception e) {
        Location location = new JmlAst(node).getLocation();
        Throwable cause = e;
        BuildingException be = new BuildingException(location,
            cause.getMessage() == null ? cause.toString() : cause.getMessage());
        be.initCause(cause);
        throw be;
    }

    private static void raiseError(Node node, String message, Object... args) {
        throw new BuildingException(new JmlAst(node).getLocation(), format(message, args));
    }
}
