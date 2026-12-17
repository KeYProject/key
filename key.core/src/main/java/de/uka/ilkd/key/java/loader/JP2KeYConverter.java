/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.net.URI;
import java.util.*;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.CompilationUnit;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.annotation.*;
import de.uka.ilkd.key.java.ast.ccatch.*;
import de.uka.ilkd.key.java.ast.declaration.*;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.expression.*;
import de.uka.ilkd.key.java.ast.expression.BinaryAssignment.BinaryAssignmentKind;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.*;
import de.uka.ilkd.key.java.ast.expression.operator.*;
import de.uka.ilkd.key.java.ast.pattern.AnyPattern;
import de.uka.ilkd.key.java.ast.pattern.Pattern;
import de.uka.ilkd.key.java.ast.pattern.RecordPattern;
import de.uka.ilkd.key.java.ast.pattern.RecordPatternComponent;
import de.uka.ilkd.key.java.ast.pattern.TypePattern;
import de.uka.ilkd.key.java.ast.reference.*;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.java.transformations.ConstantExpressionEvaluator;
import de.uka.ilkd.key.java.transformations.MarkerStatementHelper;
import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.java.transformations.pipeline.JavaTransformer;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.java.transformations.pipeline.TransformationPipelineServices;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.VariableNamer;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.parser.ParserException;
import de.uka.ilkd.key.rule.metaconstruct.*;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLAssertStatement;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLLoopSpec;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLMergePointDecl;

import org.key_project.logic.MetaSpace;
import org.key_project.logic.Namespace;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import com.github.javaparser.Range;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.*;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.jml.stmt.JmlExpressionStmt;
import com.github.javaparser.ast.jml.stmt.JmlExpressionStmt.JmlStmtKind;
import com.github.javaparser.ast.key.*;
import com.github.javaparser.ast.key.sv.*;
import com.github.javaparser.ast.modules.*;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.nodeTypes.NodeWithVariables;
import com.github.javaparser.ast.stmt.*;
import com.github.javaparser.ast.type.*;
import com.github.javaparser.ast.visitor.GenericVisitorAdapter;
import com.github.javaparser.ast.visitor.Visitable;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.resolution.declarations.ResolvedFieldDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedValueDeclaration;
import com.github.javaparser.resolution.model.typesystem.ReferenceTypeImpl;
import com.github.javaparser.resolution.types.ResolvedType;
import com.github.javaparser.resolution.types.ResolvedVoidType;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static com.github.javaparser.ast.Modifier.DefaultKeyword.*;
import static de.uka.ilkd.key.java.ast.declaration.Modifier.createModifierList;
import static de.uka.ilkd.key.java.ast.expression.UnaryAssignment.UnaryAssignmentKind.*;
import static de.uka.ilkd.key.java.ast.expression.operator.LogicFunctionalOperator.LogicFunction.*;
import static de.uka.ilkd.key.java.ast.expression.operator.UnaryOperatorKind.NEGATIVE;
import static java.lang.String.format;

/**
 * @author Alexander Weigl
 * @version 1 (05.03.22)
 */
public record JP2KeYConverter(Services services, Namespace<SchemaVariable> schemaVariables) {

    public CompilationUnit processCompilationUnit(
            com.github.javaparser.ast.CompilationUnit cu) {
        return (CompilationUnit) process(cu);
    }

    public Object process(Node block) {
        try {
            // Install the symbolSolver if the node has none.
            block.getSymbolResolver();
        } catch (IllegalStateException ignore) {
            JavaSymbolSolver symbolSolver =
                services.getJavaService().getProgramFactory().getSymbolSolver();
            Optional<com.github.javaparser.ast.CompilationUnit> compUnit =
                block.findCompilationUnit();
            compUnit.ifPresent(it -> it.setData(Node.SYMBOL_RESOLVER_KEY, symbolSolver));
        }
        return block.accept(new JP2KeYVisitor(services, schemaVariables), null);
    }
}


class JP2KeYVisitor extends GenericVisitorAdapter<Object, Void> {
    private static final Logger LOGGER = LoggerFactory.getLogger(JP2KeYConverter.class);
    private final Services services;
    private final KeYJPMapping mapping;
    private final JP2KeYTypeConverter typeConverter;
    @NonNull
    private final Namespace<SchemaVariable> schemaVariableNamespace;
    private final ConstantExpressionEvaluator evaluator;
    /**
     * Hashmap from variable spec to
     * <code>ProgramVariable</code>; this is necessary to avoid cycles when converting initializers.
     * Access to this map is performed via the method
     * <code>getProgramVariableForFieldSpecification</code>
     */
    private final Map<FullVariableDeclarator, ProgramVariable> fieldSpecificationMapping =
        new LinkedHashMap<>();
    /**
     * The program variable declared by a type pattern, attached to the declaring pattern node. The
     * variable occurs in the pattern that declares it and in every use within the pattern's
     * scope, where the symbol resolver maps the use back to the same pattern node. All
     * occurrences must be converted to the same program variable; otherwise a declaration
     * generated for the pattern variable would not be visible to its uses.
     */
    private static final DataKey<IProgramVariable> PATTERN_VARIABLE_KEY = new DataKey<>() {
    };

    JP2KeYVisitor(@NonNull Services services,
            @NonNull Namespace<SchemaVariable> schemaVariables) {
        this.services = services;
        this.mapping = services.getJavaService().getMapping();
        this.typeConverter = services.getJavaService().getTypeConverter();
        schemaVariableNamespace = schemaVariables;
        this.evaluator = new ConstantExpressionEvaluator();
    }

    private <T> T reportError(Node n, String message) {
        JavaBuildingIssue problem = new JavaBuildingIssue(message, n);
        throw new JavaBuildingExceptions(Collections.singletonList(problem));
    }

    private <T> T reportUnsupportedElement(Node n) {
        return reportError(n, "Unsupported element detected given by Java Parser: "
            + n.getMetaModel().getTypeName() + ". Please extend the KeY-Java-Hierarchy");
    }

    @NonNull
    private TypeReference requireTypeReference(Type type) {
        return accept(type);
    }

    private <O extends ProgramElement> O addToMapping(Node value, O o) {
        mapping.put(value, o);
        return o;
    }

    private static ProgramElementName createProgramElementName(SimpleName n) {
        if (n.asString().startsWith("#")) {
            throw new IllegalArgumentException(
                "Creating a program element name from a string that identifies a schema variable");
        }
        List<Comment> c = createComments(n);
        return new ProgramElementName(n.asString(), c.toArray(Comment[]::new));
    }

    /**
     * Returns the program variable bound by the given type pattern, creating it on first use.
     *
     * @param pattern the declaring type pattern
     * @param type the type of the pattern variable
     * @return the program variable bound by the pattern
     */
    private IProgramVariable getPatternVariable(TypePatternExpr pattern, TypeReference type) {
        IProgramVariable variable = pattern.findData(PATTERN_VARIABLE_KEY).orElse(null);
        if (variable == null) {
            SimpleName name = pattern.getName();
            if (name.getIdentifier().startsWith("#")) {
                variable = (ProgramSV) lookupSchemaVariable(name);
            } else {
                variable = new LocationVariable(new ProgramElementName(name.getIdentifier()), type);
            }
            pattern.setData(PATTERN_VARIABLE_KEY, variable);
        }
        return variable;
    }

    @Override
    public Object visit(ArrayAccessExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Expression expr = accept(n.getIndex());
        Expression prefix = accept(n.getName());
        // TODO weigl how to express (new int[0])[0] in Java-KeY-AST?
        return new ArrayReference(pi, c, (ReferencePrefix) prefix, ImmutableList.of(expr));
    }

    @Override
    public Object visit(ArrayCreationExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        TypeReference type = requireTypeReference(n.getElementType());
        // TODO javaparser how should int[5][4][][] be encoded in the key ast?
        ArrayInitializer ai;
        ImmutableList<Expression> children;
        if (n.getInitializer().isPresent()) {
            ai = visitArrayInitializerExpr(n.getInitializer().get(), type.getKeYJavaType());
            children = null;
        } else {
            ai = null;
            children = map(n.getLevels());
        }

        int dimensions = n.getLevels().size();
        ResolvedType rtype = n.calculateResolvedType();
        return new NewArray(pi, c, children, type, getKeYJavaType(rtype), dimensions, ai);
    }

    /**
     * Converts an array initializer without {@code new} (JLS 10.6). It initializes a declared
     * variable or, after the pipeline moved an instance field initializer into the constructor, the
     * target of an assignment. Its type is the type of that variable.
     */
    @Override
    public Object visit(ArrayInitializerExpr n, Void arg) {
        final ResolvedType type = switch (n.getParentNode().orElseThrow()) {
            case VariableDeclarator v -> v.getType().resolve();
            case AssignExpr a -> a.getTarget().calculateResolvedType();
            default -> reportUnsupportedElement(n);
        };
        return visitArrayInitializerExpr(n, getKeYJavaType(type));
    }

    private ArrayInitializer visitArrayInitializerExpr(ArrayInitializerExpr n, KeYJavaType type) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ArrayList<Expression> list = new ArrayList<Expression>(n.getValues().size());
        for (com.github.javaparser.ast.expr.Expression node : n.getValues()) {
            Expression expr;
            if (node instanceof ArrayInitializerExpr) {
                de.uka.ilkd.key.java.ast.abstraction.ArrayType array =
                    ((de.uka.ilkd.key.java.ast.abstraction.ArrayType) type.getJavaType());
                expr = visitArrayInitializerExpr((ArrayInitializerExpr) node,
                    array.getBaseType().getKeYJavaType());
            } else {
                expr = accept(node);
            }
            list.add(expr);
        }
        ImmutableList<Expression> children = ImmutableList.fromList(list);
        return new ArrayInitializer(pi, c, children, type);
    }

    @Override
    public Object visit(AssertStmt n, Void arg) {
        Expression cond = accept(n.getCheck());
        Expression message = accepto(n.getMessage());
        return new Assert(cond, message, createPositionInfo(n));
    }

    @Override
    public Object visit(AssignExpr n, Void arg) {
        Expression target = accept(n.getTarget());
        Expression expr = accept(n.getValue());
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        var op = switch (n.getOperator()) {
            case ASSIGN -> BinaryAssignmentKind.COPY;
            case PLUS -> BinaryAssignmentKind.PLUS;
            case MINUS -> BinaryAssignmentKind.MINUS;
            case MULTIPLY -> BinaryAssignmentKind.TIMES;
            case DIVIDE -> BinaryAssignmentKind.DIVIDE;
            case BINARY_AND -> BinaryAssignmentKind.BINARY_AND;
            case BINARY_OR -> BinaryAssignmentKind.BINARY_OR;
            case XOR -> BinaryAssignmentKind.BINARY_XOR;
            case REMAINDER -> BinaryAssignmentKind.MODULO;
            case LEFT_SHIFT -> BinaryAssignmentKind.SHIFT_LEFT;
            case SIGNED_RIGHT_SHIFT -> BinaryAssignmentKind.SHIFT_RIGHT;
            case UNSIGNED_RIGHT_SHIFT -> BinaryAssignmentKind.UNSIGNED_SHIFT_RIGHT;
        };
        return new BinaryAssignment(pi, c, op, target, expr);
    }

    @Override
    public Object visit(BinaryExpr n, Void arg) {
        Expression lhs = (Expression) n.getLeft().accept(this, arg);
        Expression rhs = (Expression) n.getRight().accept(this, arg);
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        var op = switch (n.getOperator()) {
            case OR -> BinaryOperatorKind.LOGICAL_OR;
            case AND -> BinaryOperatorKind.LOGICAL_AND;
            case BINARY_OR -> BinaryOperatorKind.BINARY_OR;
            case BINARY_AND -> BinaryOperatorKind.BINARY_AND;
            case XOR -> BinaryOperatorKind.BINARY_XOR;
            case EQUALS -> BinaryOperatorKind.EQUALS;
            case NOT_EQUALS -> BinaryOperatorKind.NOT_EQUALS;
            case LESS -> BinaryOperatorKind.LESS_THAN;
            case GREATER -> BinaryOperatorKind.GREATER_THAN;
            case LESS_EQUALS -> BinaryOperatorKind.LESS_OR_EQUALS;
            case GREATER_EQUALS -> BinaryOperatorKind.GREATER_OR_EQUALS;
            case LEFT_SHIFT -> BinaryOperatorKind.SHIFT_LEFT;
            case SIGNED_RIGHT_SHIFT -> BinaryOperatorKind.SHIFT_RIGHT;
            case UNSIGNED_RIGHT_SHIFT -> BinaryOperatorKind.UNSIGNED_SHIFT_RIGHT;
            case PLUS -> BinaryOperatorKind.PLUS;
            case MINUS -> BinaryOperatorKind.MINUS;
            case MULTIPLY -> BinaryOperatorKind.TIMES;
            case DIVIDE -> BinaryOperatorKind.DIVIDE;
            case REMAINDER -> BinaryOperatorKind.MODULO;
            default ->
                throw new IllegalStateException("JML operators not allowed: " + n.getOperator());
        };
        return new BinaryOperator(pi, c, op, lhs, rhs);
    }

    @Override
    public Object visit(BlockStmt n, Void arg) {
        ImmutableList<Statement> body = map(n.getStatements());
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new StatementBlock(pi, c, body, getSpec(n));
    }

    @Override
    public Object visit(BooleanLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new BooleanLiteral(pi, c, n.getValue());
    }

    @Override
    public Object visit(BreakStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Label name = simpleNameToLabel(n.getLabel());
        return new Break(pi, c, name);
    }

    @Override
    public Object visit(CastExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        TypeReference type = requireTypeReference(n.getType());
        return new TypeCast(pi, c, accept(n.getExpression()), type);
    }

    @Override
    public Object visit(CatchClause n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        if (n instanceof KeyCatchClauseSV sv) {
            SchemaVariable v = lookupSchemaVariable(new Name(sv.getSchemaVar()));
            if (!(v instanceof ProgramSV)) {
                reportError(n, "Catch");
            }
            return v;
        } else {
            ParameterDeclaration param = accept(n.getParameter());
            return new Catch(pi, c, param, accept(n.getBody()));
        }
    }

    @Override
    public Object visit(CharLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new CharLiteral(pi, c, n.asChar());
    }

    @Override
    public Object visit(ClassOrInterfaceDeclaration n, Void arg) {
        final ReferenceTypeImpl ref = new ReferenceTypeImpl(n.resolve());
        KeYJavaType kjt = createOrCachedKeyJavaType(ref);

        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ProgramElementName name = createProgramElementName(n.getName());
        ProgramElementName fullName = new ProgramElementName(n.getFullyQualifiedName().get());
        boolean isLibrary = mapping.isParsingLibraries();
        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> modArray =
            map(n.getModifiers());
        ImmutableList<MemberDeclaration> members = map(n.getMembers());
        boolean parentIsInterface = false;

        ImmutableList<TypeReference> e = map(n.getExtendedTypes());
        ImmutableList<TypeReference> i = map(n.getImplementedTypes());
        Extends extending = new Extends(e);
        Implements implementing = new Implements(i);

        TypeDeclaration td;
        if (n.isInterface()) {
            td = new InterfaceDeclaration(
                pi, c, modArray, name, fullName, members,
                parentIsInterface, isLibrary, extending, getClassSpec(n));
        } else {
            td = new ClassDeclaration(pi, c, modArray, name, fullName, members, parentIsInterface,
                isLibrary, extending, implementing, n.isInnerClass(), n.isLocalClassDeclaration(),
                false, ImmutableList.fromList(getClassSpec(n)));
        }
        kjt.setJavaType(td);
        mapping.registerType(ref, kjt);
        return addToMapping(n, td);
    }

    private KeYJavaType createOrCachedKeyJavaType(ReferenceTypeImpl ref) {
        KeYJavaType kjt = getCachedKeYJavaType(ref);
        if (kjt != null) {
            return kjt;
        }
        return typeConverter.addReferenceType(ref.asReferenceType());
    }

    @NonNull
    @SuppressWarnings("unchecked") // the visitor API is untyped; the caller determines the target
    // type from the visited node
    private <T> T accept(@NonNull Node check) {
        return Objects.requireNonNull((T) check.accept(this, null));
    }

    @Nullable
    @SuppressWarnings("unchecked") // see accept: the target type T is determined by the caller
    private <T> T acceptn(@Nullable Node check) {
        return check != null ? (T) accept(check) : null;
    }

    private boolean parentIsInterface(@NonNull Node n) {
        if (n.getParentNode().isPresent()) {
            Node parent = n.getParentNode().get();
            if (parent instanceof ClassOrInterfaceDeclaration) {
                return ((ClassOrInterfaceDeclaration) parent).isInterface();
            }

            if (parent instanceof AnnotationDeclaration) {
                return false;
            }
        }
        return false;
    }

    @NonNull
    private static PositionInfo createPositionInfo(Node node) {
        if (node.getRange().isEmpty()) {
            return PositionInfo.UNDEFINED;
        }
        Range r = node.getRange().get();

        URI uri = node.findCompilationUnit()
                .flatMap(com.github.javaparser.ast.CompilationUnit::getStorage)
                .map(it -> it.getPath().toUri()).orElse(null);
        Position startPos = JavaSourceLocations.positionFromJP(r.begin);
        Position endPos = JavaSourceLocations.positionFromJP(r.end);
        return new PositionInfo(startPos, endPos, uri);
    }

    @Override
    public Object visit(ClassOrInterfaceType n, Void arg) {
        if (n.getTypeArguments().isPresent()) {
            return reportError(n, "Type arguments found.");
        }

        return getKeYJavaType(n);
    }

    @Override
    public Object visit(com.github.javaparser.ast.CompilationUnit n, Void arg) {
        return new CompilationUnit(
            createPositionInfo(n), createComments(n),
            accepto(n.getPackageDeclaration()),
            map(n.getImports()),
            map(n.getTypes()));
    }

    private static List<Comment> createComments(Node n) {
        ArrayList<Comment> comments = new ArrayList<Comment>();
        // if (n.containsData(JMLCommentTransformer.BEFORE_COMMENTS)) {
        // comments.addAll(n.getData(JMLCommentTransformer.BEFORE_COMMENTS).stream()
        // .map(c -> new Comment(c.asString(), createPositionInfo(c))).toList());
        // }
        comments.addAll(n.getAssociatedSpecificationComments()
                .map(l -> l.stream().map(c -> new Comment(c.asString(), createPositionInfo(c)))
                        .toList())
                .orElse(Collections.emptyList()));
        return comments;
    }

    /**
     * Instantiates a registered transformer by matching one of its public constructors against the
     * converted meta-construct arguments. See {@link #getMatchingConstructor} for the matching
     * rules.
     */
    private ProgramTransformer instantiate(Class<? extends ProgramTransformer> transformer,
            List<?> args, Node n) {
        final Constructor<?> ctor = getMatchingConstructor(transformer, args, n);
        try {
            return (ProgramTransformer) ctor.newInstance(args.toArray());
        } catch (IllegalAccessException | InstantiationException e) {
            return reportError(n, "Cannot instantiate " + transformer.getSimpleName() + ": " + e);
        } catch (InvocationTargetException e) {
            return reportError(n, "Cannot instantiate " + transformer.getSimpleName() + ": "
                + e.getCause());
        }
    }

    /**
     * Selects the constructor of {@code transformer} that fits {@code args}: it must have the same
     * arity and every parameter must accept the corresponding argument ({@code null} arguments
     * match any non-primitive parameter). If several constructors fit, the most specific one wins:
     * fewer widening steps from the runtime argument types to the parameter types, then more
     * {@link SchemaVariable} parameters (the taclet-facing constructors), and finally a
     * deterministic order via the parameter type names.
     */
    private Constructor<?> getMatchingConstructor(Class<? extends ProgramTransformer> transformer,
            List<?> args, Node n) {
        final List<Constructor<?>> candidates = new ArrayList<>();
        for (Constructor<?> ctor : transformer.getConstructors()) {
            final Class<?>[] params = ctor.getParameterTypes();
            if (params.length != args.size()) {
                continue;
            }
            boolean matches = true;
            for (int i = 0; i < params.length; i++) {
                final Object a = args.get(i);
                if (a != null && !params[i].isInstance(a)) {
                    matches = false;
                    break;
                }
            }
            if (matches) {
                candidates.add(ctor);
            }
        }
        if (candidates.isEmpty()) {
            return reportError(n, "No constructor of " + transformer.getSimpleName()
                + " accepts " + args.size() + " meta-construct arguments " + args);
        }
        candidates.sort((a, b) -> {
            // Prefer the taclet-facing constructor, which takes the schema variable(s) directly,
            // e.g. PostWork(SchemaVariable) over PostWork(ProgramVariable).
            int cmp = Integer.compare(schemaVariableParams(b), schemaVariableParams(a));
            if (cmp != 0) {
                return cmp;
            }
            cmp = Integer.compare(wideningSteps(a, args), wideningSteps(b, args));
            if (cmp != 0) {
                return cmp;
            }
            return Arrays.toString(a.getParameterTypes())
                    .compareTo(Arrays.toString(b.getParameterTypes()));
        });
        return candidates.get(0);
    }

    /**
     * @return the number of parameters that accept a {@link SchemaVariable}
     */
    private static int schemaVariableParams(Constructor<?> ctor) {
        return (int) Arrays.stream(ctor.getParameterTypes())
                .filter(SchemaVariable.class::isAssignableFrom).count();
    }

    /**
     * @return the total number of widening steps from the runtime type of each argument to the
     *         corresponding constructor parameter type
     */
    private static int wideningSteps(Constructor<?> ctor, List<?> args) {
        final Class<?>[] params = ctor.getParameterTypes();
        int steps = 0;
        for (int i = 0; i < params.length; i++) {
            final Object a = args.get(i);
            if (a != null) {
                steps += wideningSteps(a.getClass(), params[i]);
            }
        }
        return steps;
    }

    /**
     * @return the minimal number of steps from {@code from} to {@code to} in the class/interface
     *         hierarchy
     */
    private static int wideningSteps(Class<?> from, Class<?> to) {
        if (from == to) {
            return 0;
        }
        final ArrayDeque<Class<?>> work = new ArrayDeque<>();
        final Map<Class<?>, Integer> dist = new HashMap<>();
        work.add(from);
        dist.put(from, 0);
        while (!work.isEmpty()) {
            final Class<?> current = work.removeFirst();
            final int d = dist.get(current);
            if (current == to) {
                return d;
            }
            for (Class<?> next : supertypes(current)) {
                if (!dist.containsKey(next)) {
                    dist.put(next, d + 1);
                    work.add(next);
                }
            }
        }
        return Integer.MAX_VALUE; // unreachable: assignability was checked before
    }

    private static Collection<Class<?>> supertypes(Class<?> c) {
        final Collection<Class<?>> result = new ArrayList<>();
        if (c.getSuperclass() != null) {
            result.add(c.getSuperclass());
        }
        Collections.addAll(result, c.getInterfaces());
        return result;
    }

    @SuppressWarnings("unchecked")
    private <T> ImmutableList<T> map(NodeList<? extends Visitable> nodes) {
        ArrayList<T> list = new ArrayList<T>(nodes.size());
        for (Node node : nodes) {
            Object res = node.accept(this, null);
            list.add((T) Objects.requireNonNull(res));
        }
        return ImmutableList.fromList(list);
    }

    @SuppressWarnings("unchecked")
    private <T> ImmutableList<T> flatMap(NodeList<? extends Visitable> nodes) {
        List<T> seq = nodes.stream()
                .flatMap(it -> ((List<T>) Objects.requireNonNull(it.accept(this, null))).stream())
                .collect(Collectors.toList());
        return ImmutableList.fromList(seq);
    }

    @Nullable
    private <R> R accepto(Optional<? extends Node> node) {
        return node.<R>map(this::accept).orElse(null);
    }

    @Override
    public Object visit(ConditionalExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new Conditional(pi, c,
            accept(n.getCondition()),
            accept(n.getThenExpr()),
            accept(n.getElseExpr()));
    }

    @Override
    public Object visit(ConstructorDeclaration n, Void arg) {
        boolean isInInterface = parentIsInterface(n);
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ImmutableList<TypeReference> exc = map(n.getThrownExceptions());
        Throws thr = exc.isEmpty() ? null : new Throws(null, null, exc);
        final BlockStmt body = n.body();
        de.uka.ilkd.key.java.ast.declaration.ConstructorDeclaration cd =
            new de.uka.ilkd.key.java.ast.declaration.ConstructorDeclaration(pi, c,
                map(n.getModifiers()),
                null,
                null,
                createProgramElementName(n.getName()),
                map(n.getParameters()),
                thr,
                body != null ? accept(body) : new StatementBlock(), isInInterface,
                getSpec(n));

        ClassOrInterfaceDeclaration clazz = getContainingClass(n);
        try {
            ResolvedReferenceTypeDeclaration containing = clazz.resolve();

            final HeapLDT heapLDT = typeConverter.getTypeConverter().getHeapLDT();
            Sort heapSort = heapLDT == null ? JavaDLTheory.ANY : heapLDT.targetSort();

            // store container type as member when visiting type declaration.
            final KeYJavaType containerKJT =
                getCachedKeYJavaType(new ReferenceTypeImpl(containing));
            ProgramMethod method =
                new ProgramMethod(cd, containerKJT, KeYJavaType.VOID_TYPE, PositionInfo.UNDEFINED,
                    heapSort, heapLDT == null ? 1 : heapLDT.getAllHeaps().size() - 1);
            return addToMapping(n, method);
        } catch (IllegalStateException e) {
            e.printStackTrace();
            throw e;
        }
    }

    @Override
    public Object visit(ContinueStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Label name = simpleNameToLabel(n.getLabel());
        return new Continue(pi, c, name);
    }

    private Label nameToLabel(@Nullable Name name) {
        if (name == null) {
            return null;
        }

        String str = name.asString();
        if (str.startsWith("#")) {
            return (Label) lookupSchemaVariable(str, name);
        }
        return new ProgramElementName(str);
    }

    private Label nameToLabel(Optional<Name> label) {
        return nameToLabel(label.orElse(null));
    }

    @Nullable
    private Label simpleNameToLabel(Optional<SimpleName> label) {
        return label.map(l -> {
            if (l.asString().startsWith("#")) {
                return (Label) lookupSchemaVariable(l.asString(), l);
            }
            return createProgramElementName(l);
        }).orElse(null);
    }

    @Override
    public Object visit(DoStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Object guard = accept(n.getCondition());
        Object body = accept(n.getBody());
        List<TextualJMLConstruct> loopSpecs = new ArrayList<>();
        loopSpecs.addAll(getLoopSpec(n)); // loop invariants
        loopSpecs.addAll(getSpec(n)); // loop contracts
        return new Do(pi, c, new Guard((Expression) guard),
            (Statement) body, loopSpecs);
    }

    @Override
    public Object visit(DoubleLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        final String value = n.getValue();
        if (value.endsWith("f") || value.endsWith("F")) {
            return new FloatLiteral(value);
        }
        return new DoubleLiteral(pi, c, value);
    }

    @Override
    public Object visit(EmptyStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        /*
         * if (n.containsData(JMLTransformer.KEY_CONSTRUCT)) {
         * var construct = n.getData(JMLTransformer.KEY_CONSTRUCT);
         * if (construct instanceof TextualJMLAssertStatement a) {
         * return new JmlAssert(a.getKind(), a.getContext(), pi);
         * }
         * if (construct instanceof TextualJMLMergePointDecl a) {
         * var loc =
         * new LocationVariable(services.getVariableNamer().getTemporaryNameProposal("x"),
         * services.getNamespaces().sorts().lookup("boolean"));
         * return new MergePointStatement(pi, c, a, loc);
         * }
         * LOGGER.warn(n.getRange() + " Ignoring statement " + construct.getClass());
         * }
         */
        return new EmptyStatement(pi, c);
    }

    @Override
    public Object visit(EnclosedExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Object expr = accept(n.getInner());
        return new ParenthesizedExpression(pi, c, (Expression) expr);
    }


    @Override
    public Object visit(ExplicitConstructorInvocationStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ImmutableList<Expression> args = map(n.getArguments());
        if (n.isThis()) {
            return new ThisConstructorReference(args, pi, c);
        }
        ReferencePrefix qualifier =
            n.getExpression().<ReferencePrefix>map(this::accept).orElse(null);
        return new SuperConstructorReference(qualifier, args, pi, c);
    }

    @Override
    public Object visit(ExpressionStmt n, Void arg) {

        return accept(n.getExpression());
    }

    private static FieldSpecification findArrayLength(ArrayDeclaration type) {
        for (MemberDeclaration member : type.getMembers()) {
            if (!(member instanceof de.uka.ilkd.key.java.ast.declaration.FieldDeclaration field)) {
                continue;
            }
            for (FieldSpecification spec : field.getFieldSpecifications()) {
                if (Objects.equals(spec.getName(), "length")) {
                    return spec;
                }
            }
        }
        throw new IllegalStateException("array type without length field");
    }

    @Override
    public Object visit(FieldAccessExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        if (n.getNameAsString().startsWith("#")) {
            ReferencePrefix scope = (ReferencePrefix) n.getScope().accept(this, arg);
            SchemaVariable name = lookupSchemaVariable(n.getName());
            return new SchematicFieldReference(pi, c, name, scope);
        }
        if ("length".equals(n.getName().getId())) {
            // Handle .length access of sequences
            // TODO: Move this to KeYJavaParser project once its aware of logical types
            ResolvedType ty = n.scope().calculateResolvedType();
            if (ty instanceof ReferenceTypeImpl rti && rti.getTypeDeclaration().isPresent() &&
                    rti.getTypeDeclaration().get() instanceof ResolvedLogicalType rlt
                    && rlt.getKeYJavaType().getSort() == services.getTypeConverter().getSeqLDT()
                            .targetSort()) {
                Expression child = (Expression) n.scope().accept(this, null);
                return new LogicFunctionalOperator(pi, c, SeqLength, child);
            }
        }
        try {
            ResolvedValueDeclaration target = n.resolve();
            ResolvedType rtype = n.calculateResolvedType();

            String descriptor = "L%s/%s;".formatted(
                n.getScope().toString().replace(".", "/"),
                n.getNameAsString());

            // If this is an access to <expr>.length, and <expr> is of type array.
            // then we need to use the special single field of array.
            if (target == JavaSymbolSolver.ArrayLengthValueDeclaration.INSTANCE) {
                ReferencePrefix prefix = accept(n.getScope());
                return new FieldReference(pi, c, services.getJavaInfo().getArrayLength(), prefix);
            }

            boolean notFullyQualifiedName = !rtype.toDescriptor().equals(descriptor);

            if (target.asField().toAst().isEmpty()) {
                throw new ConvertException("Field " + target.asField().getName() +
                    " cannot be converted into an AST node. Note: Bytecode parsing " +
                    "is not supported.", n);
            }

            Node fieldNode = target.asField().toAst().get();

            if (!(fieldNode instanceof FieldDeclaration fldDecl)) {
                throw new ConvertException(
                    "Unexpected node type: " + fieldNode.getClass() + " of node " + fieldNode, n);
            }

            List<VariableDeclarator> variableCandidates = fldDecl.getVariables().stream()
                    .filter(v -> v.getName().asString().equals(n.getNameAsString()))
                    .collect(Collectors.toList());

            if (variableCandidates.size() != 1) {
                throw new ConvertException("Name of field not unique: " + n.getNameAsString(), n);
            }

            final VariableDeclarator varDecl = variableCandidates.getFirst();

            boolean isModel = fldDecl.hasModifier(JML_MODEL);
            boolean isGhost = fldDecl.hasModifier(JML_GHOST);

            @SuppressWarnings("unchecked") // findAncestor takes a parameterized Class... vararg,
            // which requires an unchecked generic array creation
            final ClassOrInterfaceDeclaration ancestor =
                varDecl.findAncestor(ClassOrInterfaceDeclaration.class).orElse(null);
            final FullVariableDeclarator decl = new FullVariableDeclarator(varDecl, ancestor,
                fldDecl.isFinal(), fldDecl.isStatic(),
                isModel, isGhost);
            final ProgramVariable variable = getProgramVariableForFieldSpecification(decl);

            if (notFullyQualifiedName) { // regular field access
                // Only accesses through an explicit or implicit `this` (or `super`) need an
                // instance receiver. Accesses through other expressions, e.g. a local variable in
                // `ra.a`, are valid in static contexts and must not be rejected.
                if (n.getScope() instanceof ThisExpr || n.getScope() instanceof SuperExpr) {
                    checkInstanceFieldAccess(n, n.getNameAsString(), variable);
                }
                ReferencePrefix prefix = accept(n.getScope());
                return new FieldReference(pi, c, variable, prefix);
            } else {
                return new FieldReference(pi, c, variable, translatePackageReference(n.getScope()));
            }
        } catch (UnsolvedSymbolException e) {
            // jmlparser cannot resolve a field access whose scope is a pattern variable; the
            // scope expression itself is resolved by the fallback in visit(NameExpr).
            Object fallback = resolveFieldAccessFallback(n, pi, c);
            if (fallback != null) {
                return fallback;
            }
            try {
                ResolvedType type = n.calculateResolvedType();
                KeYJavaType keyType = getKeYJavaType(type);
                return new TypeRef(keyType);
            } catch (UnsolvedSymbolException e1) {
                throw new ParserException("Cannot resolve '" + n + "'. No variable, field, or type "
                    + "with this name is in scope here (check for typos).",
                    JavaSourceLocations.locationFromNode(n));
            }
        }
    }

    /**
     * Resolves {@code scope.name} from the KeY type of the already resolved scope when jmlparser
     * cannot resolve the field access (for example {@code a.g} on a pattern variable).
     */
    private @Nullable Object resolveFieldAccessFallback(FieldAccessExpr n, PositionInfo pi,
            List<Comment> c) {
        try {
            Object scope = n.getScope().accept(this, null);
            if (!(scope instanceof Expression expression)
                    || !(expression instanceof ReferencePrefix prefix)) {
                return null;
            }
            ResolvedType resolvedScope = null;
            if (n.getScope() instanceof NameExpr nameExpr) {
                TypePatternExpr pattern = findTypePatternInScope(nameExpr);
                if (pattern != null) {
                    try {
                        resolvedScope = patternScopeType(pattern);
                    } catch (RuntimeException ignored) {
                        // fall back to the resolved scope below
                    }
                }
            }
            if (resolvedScope == null) {
                resolvedScope = n.getScope().calculateResolvedType();
            }
            if (!resolvedScope.isReferenceType()) {
                return null;
            }
            var declaration = resolvedScope.asReferenceType().getTypeDeclaration().orElse(null);
            if (declaration == null) {
                return null;
            }
            ResolvedFieldDeclaration fieldDecl = declaration.getAllFields().stream()
                    .filter(field -> field.getName().equals(n.getNameAsString()))
                    .findFirst().orElse(null);
            if (fieldDecl == null || fieldDecl.toAst().isEmpty()) {
                return null;
            }
            Node fieldNode = fieldDecl.toAst().get();
            if (!(fieldNode instanceof FieldDeclaration fldDecl)) {
                return null;
            }
            List<VariableDeclarator> variableCandidates = fldDecl.getVariables().stream()
                    .filter(v -> v.getName().asString().equals(n.getNameAsString()))
                    .toList();
            if (variableCandidates.size() != 1) {
                return null;
            }
            VariableDeclarator varDecl = variableCandidates.getFirst();
            boolean isModel = fldDecl.hasModifier(JML_MODEL);
            boolean isGhost = fldDecl.hasModifier(JML_GHOST);
            FullVariableDeclarator decl = new FullVariableDeclarator(varDecl,
                varDecl.findAncestor(ClassOrInterfaceDeclaration.class).orElse(null),
                fldDecl.isFinal(), fldDecl.isStatic(), isModel, isGhost);
            ProgramVariable field = getProgramVariableForFieldSpecification(decl);
            return new FieldReference(pi, c, field, prefix);
        } catch (RuntimeException e) {
            return null;
        }
    }

    /**
     * Finds the type pattern that declares a variable with the name of {@code name} and whose
     * scope contains the name expression. This is the KeY-side fallback for the jmlparser symbol
     * solver, which does not yet resolve pattern variables in the branches of {@code ?:} or as
     * the scope of a field access.
     */
    private static @Nullable TypePatternExpr findTypePatternInScope(NameExpr name) {
        String identifier = name.getNameAsString();
        Node current = name;
        while (current.getParentNode().isPresent()) {
            Node parent = current.getParentNode().get();
            if (parent instanceof ConditionalExpr conditional) {
                if (contains(conditional.getThenExpr(), current)
                        || contains(conditional.getElseExpr(), current)) {
                    TypePatternExpr pattern =
                        findPattern(conditional.getCondition(), identifier);
                    if (pattern != null) {
                        return pattern;
                    }
                }
            } else if (parent instanceof IfStmt ifStmt) {
                if (contains(ifStmt.getThenStmt(), current)
                        || contains(ifStmt.getElseStmt().orElse(null), current)) {
                    TypePatternExpr pattern = findPattern(ifStmt.getCondition(), identifier);
                    if (pattern != null) {
                        return pattern;
                    }
                }
            } else if (parent instanceof BinaryExpr binary
                    && (binary.getOperator() == BinaryExpr.Operator.AND
                            || binary.getOperator() == BinaryExpr.Operator.OR)) {
                if (contains(binary.getRight(), current)) {
                    TypePatternExpr pattern = findPattern(binary.getLeft(), identifier);
                    if (pattern != null) {
                        return pattern;
                    }
                }
            } else if (parent instanceof UnaryExpr unary
                    && unary.getOperator() == UnaryExpr.Operator.LOGICAL_COMPLEMENT) {
                TypePatternExpr pattern = findPattern(unary.getExpression(), identifier);
                if (pattern != null) {
                    return pattern;
                }
            } else if (parent instanceof WhileStmt whileStmt) {
                TypePatternExpr pattern = findPattern(whileStmt.getCondition(), identifier);
                if (pattern != null) {
                    return pattern;
                }
            } else if (parent instanceof DoStmt doStmt) {
                TypePatternExpr pattern = findPattern(doStmt.getCondition(), identifier);
                if (pattern != null) {
                    return pattern;
                }
            } else if (parent instanceof ForStmt forStmt && forStmt.getCompare().isPresent()) {
                TypePatternExpr pattern =
                    findPattern(forStmt.getCompare().get(), identifier);
                if (pattern != null) {
                    return pattern;
                }
            } else if (parent instanceof BlockStmt block
                    && current instanceof com.github.javaparser.ast.stmt.Statement stmt) {
                // JLS 6.3.2.2/6.3.2.3: a pattern variable introduced by a preceding if or loop is
                // in scope after it when the continuation is only reachable with that binding.
                var statements = block.getStatements();
                int index = -1;
                for (int i = 0; i < statements.size(); i++) {
                    if (statements.get(i) == stmt) {
                        index = i;
                        break;
                    }
                }
                for (int i = index - 1; i >= 0; i--) {
                    TypePatternExpr pattern = patternMatchedAfter(statements.get(i), identifier);
                    if (pattern != null) {
                        return pattern;
                    }
                }
            } else if (parent instanceof MethodDeclaration
                    || parent instanceof ClassOrInterfaceDeclaration) {
                // do not leak a pattern from an enclosing declaration into a nested method/class;
                // a lambda, in contrast, may capture an effectively final pattern variable
                return null;
            }
            current = parent;
        }
        return null;
    }

    private static @Nullable TypePatternExpr findPattern(Node expression, String identifier) {
        return expression.findAll(TypePatternExpr.class).stream()
                .filter(pattern -> pattern.getName().asString().equals(identifier))
                .findFirst().orElse(null);
    }

    /**
     * Returns the type pattern that is definitely matched after {@code stmt} completed normally
     * (JLS 6.3.2.2, 6.3.2.3).
     */
    private static @Nullable TypePatternExpr patternMatchedAfter(
            com.github.javaparser.ast.stmt.Statement stmt, String identifier) {
        if (stmt instanceof IfStmt ifStmt) {
            if (cannotCompleteNormally(ifStmt.getThenStmt())) {
                TypePatternExpr pattern =
                    findPatternWhen(ifStmt.getCondition(), identifier, false);
                if (pattern != null) {
                    return pattern;
                }
            }
            if (ifStmt.getElseStmt().isPresent()
                    && cannotCompleteNormally(ifStmt.getElseStmt().get())) {
                return findPatternWhen(ifStmt.getCondition(), identifier, true);
            }
        } else if (stmt instanceof WhileStmt whileStmt) {
            if (hasUnlabeledBreak(whileStmt.getBody())) {
                return null;
            }
            return findPatternWhen(whileStmt.getCondition(), identifier, false);
        } else if (stmt instanceof DoStmt doStmt) {
            if (hasUnlabeledBreak(doStmt.getBody())) {
                return null;
            }
            return findPatternWhen(doStmt.getCondition(), identifier, false);
        } else if (stmt instanceof ForStmt forStmt && forStmt.getCompare().isPresent()) {
            if (hasUnlabeledBreak(forStmt.getBody())) {
                return null;
            }
            return findPatternWhen(forStmt.getCompare().get(), identifier, false);
        }
        return null;
    }

    /**
     * Searches {@code expression} for a type pattern named {@code identifier} that is definitely
     * matched when the expression evaluates to {@code whenTrue}.
     */
    private static @Nullable TypePatternExpr findPatternWhen(
            com.github.javaparser.ast.expr.Expression expression, String identifier,
            boolean whenTrue) {
        if (expression instanceof EnclosedExpr enclosed) {
            return findPatternWhen(enclosed.getInner(), identifier, whenTrue);
        }
        if (expression instanceof UnaryExpr unary
                && unary.getOperator() == UnaryExpr.Operator.LOGICAL_COMPLEMENT) {
            return findPatternWhen(unary.getExpression(), identifier, !whenTrue);
        }
        if (expression instanceof InstanceOfExpr instanceofExpr) {
            if (!whenTrue) {
                return null;
            }
            return instanceofExpr.getPattern()
                    .filter(TypePatternExpr.class::isInstance)
                    .map(TypePatternExpr.class::cast)
                    .filter(pattern -> pattern.getNameAsString().equals(identifier))
                    .orElse(null);
        }
        if (expression instanceof BinaryExpr binary) {
            if (binary.getOperator() == BinaryExpr.Operator.AND) {
                if (whenTrue) {
                    TypePatternExpr left = findPatternWhen(binary.getLeft(), identifier, true);
                    return left != null ? left
                            : findPatternWhen(binary.getRight(), identifier, true);
                }
                return findPatternWhen(binary.getLeft(), identifier, false);
            }
            if (binary.getOperator() == BinaryExpr.Operator.OR) {
                if (!whenTrue) {
                    TypePatternExpr left = findPatternWhen(binary.getLeft(), identifier, false);
                    return left != null ? left
                            : findPatternWhen(binary.getRight(), identifier, false);
                }
                return findPatternWhen(binary.getLeft(), identifier, true);
            }
        }
        return null;
    }

    /**
     * Conservative check whether the statement cannot complete normally (JLS 14.22), mirroring
     * the KeY AST analysis for statements of the Java parser AST.
     */
    private static boolean cannotCompleteNormally(
            com.github.javaparser.ast.stmt.Statement stmt) {
        if (stmt instanceof ReturnStmt || stmt instanceof ThrowStmt
                || stmt instanceof BreakStmt || stmt instanceof ContinueStmt) {
            return true;
        }
        if (stmt instanceof BlockStmt block) {
            return block.getStatements().stream()
                    .anyMatch(JP2KeYVisitor::cannotCompleteNormally);
        }
        if (stmt instanceof IfStmt ifStmt) {
            return ifStmt.getElseStmt().isPresent()
                    && cannotCompleteNormally(ifStmt.getThenStmt())
                    && cannotCompleteNormally(ifStmt.getElseStmt().get());
        }
        if (stmt instanceof SynchronizedStmt synchronizedStmt) {
            return cannotCompleteNormally(synchronizedStmt.getBody());
        }
        if (stmt instanceof LabeledStmt labeledStmt) {
            return cannotCompleteNormally(labeledStmt.getStatement());
        }
        return false;
    }

    private static boolean hasUnlabeledBreak(com.github.javaparser.ast.stmt.Statement body) {
        return body.findAll(BreakStmt.class).stream()
                .anyMatch(breakStmt -> breakStmt.getLabel().isEmpty());
    }

    private static boolean contains(Node ancestor, Node node) {
        for (Node current = node; current != null; current = current.getParentNode().orElse(null)) {
            if (current == ancestor) {
                return true;
            }
        }
        return false;
    }

    @Override
    public Object visit(TypeExpr n, Void arg) {
        ResolvedType rt = n.calculateResolvedType();
        KeYJavaType kjt = getKeYJavaType(rt);
        ImmutableList<Annotation> annots = map(n.getType().getAnnotations());
        return new TypeRef(kjt, annots, 0);
    }

    private KeYJavaType getCachedKeYJavaType(ResolvedType rtype) {
        return typeConverter.getKeYJavaType(rtype, true);
    }

    private KeYJavaType getKeYJavaType(ResolvedType rtype) {
        return typeConverter.getKeYJavaType(rtype, false);
    }

    private ClassOrInterfaceDeclaration getContainingClass(Node node) {
        if (node instanceof ClassOrInterfaceDeclaration) {
            node = node.getParentNode().orElse(null);
        }
        while (node != null) {
            if (node instanceof ClassOrInterfaceDeclaration) {
                return (ClassOrInterfaceDeclaration) node;
            }
            node = node.getParentNode().orElse(null);
        }
        return null;
    }

    /**
     * Returns whether the given node occurs in a static context (JLS 25, 8.1.3), i.e. in the body
     * of a static method, in a static initializer, or in the initializer of a static field.
     * <p>
     * Only the innermost enclosing member decides: nested types as well as local and anonymous
     * classes introduce their own {@code this}, and their members are reached first while walking
     * up the tree. If no enclosing member exists, the context is unknown and {@code false} is
     * returned.
     */
    private static boolean isInStaticContext(Node node) {
        Node current = node.getParentNode().orElse(null);
        while (current != null) {
            if (current instanceof MethodDeclaration method) {
                return method.isStatic();
            } else if (current instanceof ConstructorDeclaration
                    || current instanceof CompactConstructorDeclaration) {
                return false;
            } else if (current instanceof InitializerDeclaration initializer) {
                return initializer.isStatic();
            } else if (current instanceof FieldDeclaration field) {
                return field.isStatic();
            }
            current = current.getParentNode().orElse(null);
        }
        return false;
    }

    /**
     * Rejects an access to a non-static field from a static context. Java has no instance there,
     * but KeY would otherwise silently add an implicit {@code this} and fail much later with a
     * {@code NullPointerException} in the type converter.
     * <p>
     * This is only invoked when the receiver is (or would be) {@code this} or {@code super}: for
     * bare field names resolved in {@link #visit(NameExpr, Void)}, and for
     * {@code this.f} / {@code super.f} accesses in {@link #visit(FieldAccessExpr, Void)}. Accesses
     * through any other expression (e.g. a local variable in {@code ra.f}) carry their own receiver
     * and are valid in static contexts.
     *
     * @param node the field access
     * @param name the name of the accessed field, as written in the source
     * @param variable the resolved field
     */
    private void checkInstanceFieldAccess(Node node, String name, ProgramVariable variable) {
        if (!variable.isStatic() && isInStaticContext(node)) {
            reportError(node, "Instance field access '" + name
                + "' from a static context is not allowed (there is no 'this').");
        }
    }

    /**
     * Rejects a simple name of an instance field in a static context and in an explicit
     * constructor invocation of the class declaring the field or of a subclass (JLS 25, 6.5.6.1).
     * JLS 25 allows one use in such an invocation: a simple assignment to a field of the class
     * that has no initializer. KeY does not support this use yet.
     *
     * @param n the simple name
     * @param field the resolved field
     * @param variable the program variable of the field
     */
    private void checkFieldName(NameExpr n, ResolvedFieldDeclaration field,
            ProgramVariable variable) {
        checkInstanceFieldAccess(n, n.getNameAsString(), variable);
        if (variable.isStatic() || !isInConstructorInvocation(n)
                || isDeclaredInAnonymousClass(field.toAst())) {
            return;
        }
        String declaringType = field.declaringType().getQualifiedName();
        ExplicitConstructorInvocationStmt invocation =
            findConstructorInvocation(n, cls -> isSubtypeOf(cls, declaringType));
        if (invocation == null) {
            return;
        }
        if (isEarlyFieldAssignment(n, invocation) && !hasInitializer(field)
                && constructorClass(invocation).getQualifiedName().equals(declaringType)) {
            reportEarlyFieldAssignment(n, n.getNameAsString());
        }
        reportInConstructorInvocation(n, "Instance field access '" + n.getNameAsString() + "'",
            invocation);
    }

    /** Returns whether the declarator of the field has an initializer. */
    private static boolean hasInitializer(ResolvedFieldDeclaration field) {
        return field.toAst().orElse(null) instanceof FieldDeclaration declaration
                && declaration.getVariables().stream()
                        .anyMatch(variable -> variable.getNameAsString().equals(field.getName())
                                && variable.getInitializer().isPresent());
    }

    /**
     * Returns whether the node is the left-hand operand of a simple assignment in the explicit
     * constructor invocation, and no lambda expression or class body lies between them. JLS 25
     * allows such an assignment to a field of the object under construction (6.5.6.1, 15.8.3,
     * 15.8.4).
     *
     * @param target the assigned field reference
     * @param invocation the explicit constructor invocation enclosing the assignment
     * @return whether the assignment has this form
     */
    private static boolean isEarlyFieldAssignment(Node target,
            ExplicitConstructorInvocationStmt invocation) {
        if (!(target.getParentNode().orElse(null) instanceof AssignExpr assignment)
                || assignment.getOperator() != AssignExpr.Operator.ASSIGN
                || assignment.getTarget() != target) {
            return false;
        }
        for (Node current =
            assignment.getParentNode().orElseThrow(); current != invocation; current =
                current.getParentNode().orElseThrow()) {
            if (current instanceof LambdaExpr || current instanceof BodyDeclaration<?>) {
                return false;
            }
        }
        return true;
    }

    /**
     * Reports an assignment to a field in an explicit constructor invocation, which Java 25 allows
     * and KeY does not support yet.
     */
    private void reportEarlyFieldAssignment(Node node, String field) {
        reportError(node, "Assignment to the field '" + field
            + "' in an explicit constructor invocation is not yet supported (Java 25); it will be"
            + " supported together with constructor prologues.");
    }

    /**
     * Rejects a call without receiver of an instance method in a static context and in an
     * explicit constructor invocation of the innermost enclosing class that has the method as a
     * member (JLS 25, 15.12.3).
     *
     * @param n the method call
     */
    private void checkInstanceMethodCall(MethodCallExpr n) {
        boolean inStaticContext = isInStaticContext(n);
        if (n.getScope().isPresent() || !(inStaticContext || isInConstructorInvocation(n))) {
            return;
        }
        ResolvedMethodDeclaration method;
        try {
            method = n.resolve();
        } catch (RuntimeException e) {
            // Unresolvable calls are reported by the regular diagnostics later on.
            return;
        }
        if (method.isStatic()) {
            return;
        }
        String what = "Instance method call '" + n.getNameAsString() + "'";
        if (inStaticContext) {
            reportError(n, what + " from a static context is not allowed (there is no 'this').");
        }
        if (!isDeclaredInAnonymousClass(method.toAst())) {
            rejectInConstructorInvocationOfClassWithMember(n, what, method.declaringType(),
                method.accessSpecifier() == AccessSpecifier.PRIVATE);
        }
    }

    /**
     * Returns whether the member declaration belongs to the body of an anonymous class. Such a
     * member needs no check against explicit constructor invocations, because an anonymous class
     * declares no constructor and has no subclass.
     */
    private static boolean isDeclaredInAnonymousClass(Optional<Node> declaration) {
        return declaration.flatMap(Node::getParentNode)
                .map(parent -> parent instanceof ObjectCreationExpr
                        || parent instanceof EnumConstantDeclaration)
                .orElse(false);
    }

    /**
     * Rejects an unqualified creation of an inner member class in a static context and in an
     * explicit constructor invocation of the innermost enclosing class that has the inner class as
     * a member (JLS 25, 15.9.2). For an anonymous class the check applies to its superclass.
     *
     * @param n the class instance creation
     */
    private void checkInnerClassCreation(ObjectCreationExpr n) {
        boolean inStaticContext = isInStaticContext(n);
        if (n.getScope().isPresent() || !(inStaticContext || isInConstructorInvocation(n))) {
            return;
        }
        ResolvedReferenceTypeDeclaration created;
        try {
            created = typeDeclaration(n.getType());
        } catch (RuntimeException e) {
            // Unresolvable types are reported by the regular diagnostics later on.
            return;
        }
        if (!(created.toAst().orElse(null) instanceof ClassOrInterfaceDeclaration decl)
                || !isInnerMemberClass(decl)) {
            return;
        }
        String what = "Creation of the inner class '" + n.getType().getNameAsString() + "'";
        if (inStaticContext) {
            reportError(n, what
                + " from a static context is not allowed (there is no enclosing instance).");
        }
        rejectInConstructorInvocationOfClassWithMember(n, what,
            created.containerType().orElseThrow(),
            decl.isPrivate());
    }

    /**
     * Returns whether the class is an inner member class, i.e. a class member of a class that is
     * not static (JLS 25, 8.1.3). A member class of an interface is implicitly static.
     */
    private static boolean isInnerMemberClass(ClassOrInterfaceDeclaration decl) {
        return decl.isInnerClass() && !(decl.getParentNode()
                .orElse(null) instanceof ClassOrInterfaceDeclaration outer && outer.isInterface());
    }

    /**
     * Rejects the node if it occurs in an explicit constructor invocation of the innermost
     * enclosing class that has the given member. This class is the type to search of a method
     * call (JLS 25, 15.12.1) and the class whose object encloses a created inner class
     * (JLS 25, 15.9.2).
     *
     * @param node the construct that uses the member
     * @param what the description of the construct in the error message
     * @param declaringType the type declaring the member
     * @param isPrivate whether the member is private, i.e. not inherited by subclasses
     */
    private void rejectInConstructorInvocationOfClassWithMember(Node node, String what,
            ResolvedReferenceTypeDeclaration declaringType, boolean isPrivate) {
        String typeName = declaringType.getQualifiedName();
        ResolvedReferenceTypeDeclaration owner = innermostEnclosingClass(node,
            cls -> isPrivate ? cls.getQualifiedName().equals(typeName)
                    : isSubtypeOf(cls, typeName));
        if (owner != null) {
            rejectInConstructorInvocation(node, what,
                cls -> cls.getQualifiedName().equals(owner.getQualifiedName()));
        }
    }

    /**
     * Returns whether the node occurs in an explicit constructor invocation ({@code this(...)} or
     * {@code super(...)}), i.e. in its arguments or in the qualifier of {@code o.super(...)}.
     */
    private static boolean isInConstructorInvocation(Node node) {
        return node.getParentNode()
                .map(parent -> parent instanceof ExplicitConstructorInvocationStmt
                        || isInConstructorInvocation(parent))
                .orElse(false);
    }

    /**
     * Rejects the node if it occurs in an explicit constructor invocation of a constructor of a
     * class that satisfies the predicate. The invocation belongs to the early construction context
     * of the class (JLS 25, 8.8.7). The object of the class is not yet constructed there.
     *
     * @param node the rejected construct
     * @param what the description of the construct in the error message
     * @param isClass the predicate on the class of the constructor
     */
    private void rejectInConstructorInvocation(Node node, String what,
            Predicate<ResolvedReferenceTypeDeclaration> isClass) {
        ExplicitConstructorInvocationStmt invocation = findConstructorInvocation(node, isClass);
        if (invocation != null) {
            reportInConstructorInvocation(node, what, invocation);
        }
    }

    /**
     * Reports the construct as a use of the object under construction in the explicit
     * constructor invocation.
     */
    private void reportInConstructorInvocation(Node node, String what,
            ExplicitConstructorInvocationStmt invocation) {
        reportError(node, what + " in an explicit constructor invocation of '"
            + constructorClass(invocation).getQualifiedName()
            + "' is not allowed (the object is not yet constructed).");
    }

    /**
     * Returns an explicit constructor invocation that encloses the node and belongs to a
     * constructor of a class that satisfies the predicate. Several invocations enclose the node if
     * it lies in an anonymous class declared in the arguments of an invocation.
     *
     * @param node the node
     * @param isClass the predicate on the class of the constructor
     * @return the invocation, or {@code null} if no enclosing invocation belongs to such a class
     */
    private static @Nullable ExplicitConstructorInvocationStmt findConstructorInvocation(Node node,
            Predicate<ResolvedReferenceTypeDeclaration> isClass) {
        for (Node current = node.getParentNode().orElse(null); current != null; current =
            current.getParentNode().orElse(null)) {
            if (current instanceof ExplicitConstructorInvocationStmt invocation
                    && isClass.test(constructorClass(invocation))) {
                return invocation;
            }
        }
        return null;
    }

    /** Returns the class that declares the constructor containing the invocation. */
    private static ResolvedReferenceTypeDeclaration constructorClass(
            ExplicitConstructorInvocationStmt invocation) {
        return Objects.requireNonNull(innermostEnclosingClass(invocation, cls -> true));
    }

    /**
     * Returns the innermost class declaration that encloses the node and satisfies the predicate.
     * An anonymous class satisfies the predicate if its direct supertype does.
     *
     * @param node the node
     * @param accepts the predicate on the enclosing classes
     * @return the class, or {@code null} if this class is anonymous or no enclosing class satisfies
     *         the predicate
     */
    private static @Nullable ResolvedReferenceTypeDeclaration innermostEnclosingClass(Node node,
            Predicate<ResolvedReferenceTypeDeclaration> accepts) {
        Node child = node;
        for (Node parent = node.getParentNode().orElse(null); parent != null; child =
            parent, parent = parent.getParentNode().orElse(null)) {
            if (parent instanceof com.github.javaparser.ast.body.TypeDeclaration<?> type
                    && accepts.test(type.resolve())) {
                return type.resolve();
            }
            if (parent instanceof ObjectCreationExpr creation && child instanceof BodyDeclaration<?>
                    && accepts.test(typeDeclaration(creation.getType()))) {
                return null;
            }
        }
        return null;
    }

    /**
     * Returns whether the class is the type with the given qualified name or a subtype of it.
     */
    private static boolean isSubtypeOf(ResolvedReferenceTypeDeclaration cls, String typeName) {
        return cls.getQualifiedName().equals(typeName) || cls.getAllAncestors().stream()
                .anyMatch(ancestor -> ancestor.getQualifiedName().equals(typeName));
    }

    /** Returns the declaration of the class or interface type. */
    private static ResolvedReferenceTypeDeclaration typeDeclaration(ClassOrInterfaceType type) {
        return type.resolve().asReferenceType().getTypeDeclaration().orElseThrow();
    }

    @Override
    public Object visit(JmlExpressionStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        return switch (n.getKind()) {
            case JmlStmtKind.ASSERT -> {
                TextualJMLAssertStatement construct = n.getData(MarkerStatementHelper.KEY_ASSERT);
                yield new JmlAssert(TextualJMLAssertStatement.Kind.ASSERT, construct, pi);
            }
            case JmlStmtKind.ASSUME -> {
                TextualJMLAssertStatement construct = n.getData(MarkerStatementHelper.KEY_ASSERT);
                yield new JmlAssert(TextualJMLAssertStatement.Kind.ASSUME, construct, pi);
            }
            case JmlStmtKind.SET -> {
                KeyAst.SetStatementContext context = n.getData(MarkerStatementHelper.KEY_ASSIGN);
                yield new SetStatement(context, pi);
            }
            default -> throw new IllegalStateException("Unexpected value: " + n.getKind());
        };
    }

    @Override
    public Object visit(FieldDeclaration n, Void arg) {
        ProgramElement existing = mapping.nodeToKeY(n);
        if (existing != null) {
            return existing;
        }
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        boolean isInInterface = parentIsInterface(n);
        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> modArray =
            map(n.getModifiers());
        TypeReference type = requireTypeReference(n.getVariables().get(0).getType());
        ArrayList<FieldSpecification> varsList =
            new ArrayList<FieldSpecification>(n.getVariables().size());
        for (VariableDeclarator v : n.getVariables()) {
            boolean isInstance = n.hasModifier(JML_INSTANCE);
            boolean isStatic = n.hasModifier(STATIC) || (isInInterface && !isInstance);
            boolean isFinal = n.hasModifier(FINAL) || (isInInterface && !isInstance);
            boolean isModel = n.hasModifier(JML_MODEL);
            boolean isGhost = n.hasModifier(JML_GHOST);
            @SuppressWarnings("unchecked") // findAncestor takes a parameterized Class... vararg,
            // which requires an unchecked generic array creation
            final ClassOrInterfaceDeclaration ancestor =
                v.findAncestor(ClassOrInterfaceDeclaration.class).orElse(null);
            FullVariableDeclarator decl = new FullVariableDeclarator(v, ancestor, isFinal, isStatic,
                isModel, isGhost);
            final FieldSpecification fs = visitFieldSpecification(decl);
            varsList.add(fs);
            mapping.put(v, fs);
        }
        ImmutableList<FieldSpecification> fieldSpecs = ImmutableList.fromList(varsList);
        final de.uka.ilkd.key.java.ast.declaration.FieldDeclaration decl =
            new de.uka.ilkd.key.java.ast.declaration.FieldDeclaration(pi, c, modArray, type,
                isInInterface, fieldSpecs);
        return addToMapping(n, decl);
    }

    @Override
    public Object visit(ForEachStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        LocalVariableDeclaration decl = accept(n.getVariable());
        ILoopInit init = new LoopInit(new LoopInitializer[] { decl });
        Guard guard = new Guard(null, null, accept(n.getIterable()));
        List<TextualJMLConstruct> loopSpecs = new ArrayList<>();
        loopSpecs.addAll(getLoopSpec(n)); // loop invariants
        loopSpecs.addAll(getSpec(n)); // loop contracts
        return new EnhancedFor(pi, c, init, guard, accept(n.getBody()), loopSpecs);
    }

    @Override
    public Object visit(ForStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ImmutableList<LoopInitializer> inits = map(n.getInitialization());
        ImmutableList<Expression> updates = map(n.getUpdate());
        Object guard = accepto(n.getCompare());

        IGuard forGuard;
        if (guard instanceof ProgramSV) {
            forGuard = (ProgramSV) guard;
        } else {
            forGuard = new Guard(pi, null, (Expression) guard);
        }

        ILoopInit forInit = null;
        if (inits.size() == 1 && inits.get(0) instanceof ProgramSV) {
            forInit = (ProgramSV) inits.get(0);
        } else if (!n.getInitialization().isEmpty()) {
            forInit = new LoopInit(inits);
        }

        IForUpdates forUpdates = null;
        if (updates.size() == 1 && updates.get(0) instanceof ProgramSV) {
            forUpdates = (ProgramSV) updates.get(0);
        } else if (!n.getUpdate().isEmpty()) {
            forUpdates = new ForUpdates(updates);
        }
        List<TextualJMLConstruct> loopSpecs = new ArrayList<>();
        loopSpecs.addAll(getLoopSpec(n)); // loop invariants
        loopSpecs.addAll(getSpec(n)); // loop contracts
        return new For(pi, c, forInit, forUpdates, forGuard, accept(n.getBody()), loopSpecs);
    }

    public static List<TextualJMLConstruct> getSpec(Node n) {
        try {
            return n.getData(JMLTransformer.KEY_SPEC_CASE);
        } catch (IllegalStateException e) {
            return List.of();
        }
    }

    public static List<TextualJMLLoopSpec> getLoopSpec(Node n) {
        try {
            return n.getData(JMLTransformer.KEY_LOOP_SPEC);
        } catch (IllegalStateException e) {
            return List.of();
        }
    }

    public static List<TextualJMLConstruct> getClassSpec(Node n) {
        try {
            return n.getData(JMLTransformer.KEY_CLASS_SPEC);
        } catch (IllegalStateException e) {
            return List.of();
        }
    }

    @Override
    public Object visit(IfStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Statement t = accept(n.getThenStmt());
        Statement e = accepto(n.getElseStmt());
        return new If(pi, c, accept(n.getCondition()),
            new Then(t),
            e != null ? new Else(e) : null);
    }

    @Override
    public Object visit(InitializerDeclaration n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        StatementBlock body = accept(n.getBody());
        de.uka.ilkd.key.java.ast.declaration.Modifier[] mods =
            n.isStatic()
                    ? createModifierList(ModifierKind.STATIC)
                    : createModifierList();
        return new ClassInitializer(mods, body, pi, c);
    }

    @Override
    public Object visit(InstanceOfExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Expression lhs = accept(n.getExpression());
        TypeReference type = requireTypeReference(n.getType());

        if (n.getPattern().isPresent()) {
            Pattern pattern = createPattern(n.getPattern().get());
            return new InstanceofPattern(pi, c, lhs, type, pattern);
        }

        return new Instanceof(pi, c, lhs, type);
    }

    /**
     * Converts a pattern of an {@code instanceof} expression.
     *
     * @param expr the parsed pattern
     * @return the corresponding KeY pattern
     */
    private Pattern createPattern(PatternExpr expr) {
        if (expr instanceof TypePatternExpr typePattern) {
            return createTypePattern(typePattern, null);
        } else if (expr instanceof RecordPatternExpr recordPattern) {
            return createRecordPattern(recordPattern);
        }
        return reportUnsupportedElement(expr);
    }

    /**
     * Converts a type pattern.
     *
     * @param typePattern the parsed type pattern
     * @param component the record component the pattern is matched against, or {@code null} if the
     *        pattern is the top-level pattern of an {@code instanceof} expression
     * @return a {@link TypePattern} if the pattern has to perform a type test, or an
     *         {@link AnyPattern} if the pattern is unconditional for the component type (JLS
     *         14.30.1) or uses {@code var}
     */
    private Pattern createTypePattern(TypePatternExpr typePattern,
            @Nullable ResolvedFieldDeclaration component) {
        PositionInfo pi = createPositionInfo(typePattern);
        List<Comment> c = createComments(typePattern);
        Type declaredType = typePattern.getType();

        if (declaredType.isVarType()) {
            if (component == null) {
                return reportError(typePattern,
                    "'var' is not allowed as the top-level pattern of an instanceof expression");
            }
            // JLS 14.30.1: 'var' infers the declared type of the component it is matched against
            // and is unconditional for that type, so the pattern also matches a null component.
            TypeReference inferred = new TypeRef(getKeYJavaType(component.getType()));
            VariableSpecification inferredSpecification =
                specification(pi, c, getPatternVariable(typePattern, inferred), inferred);
            return new AnyPattern(pi, c, inferred, inferredSpecification);
        }

        TypeReference type = requireTypeReference(declaredType);
        VariableSpecification specification =
            specification(pi, c, getPatternVariable(typePattern, type), type);

        if (component != null && isUnconditional(declaredType, component.getType())) {
            // JLS 14.30.1: an unconditional type pattern is resolved to a match-all pattern, i.e.
            // it also matches a null component and no type test is needed.
            return new AnyPattern(pi, c, type, specification);
        }
        return new TypePattern(pi, c, type, specification);
    }

    /**
     * Returns the type of the variable declared by a type pattern. A {@code var} pattern infers
     * the declared type of the record component it lines up with (JLS 14.30.1).
     *
     * @param pattern the type pattern
     * @return the type reference of the pattern's variable
     */
    private TypeReference patternVariableType(TypePatternExpr pattern) {
        if (!pattern.getType().isVarType()) {
            return requireTypeReference(pattern.getType());
        }
        ResolvedType componentType = recordComponentType(pattern);
        if (componentType == null) {
            throw new IllegalStateException(
                "Cannot infer the type of the 'var' pattern " + pattern.getNameAsString());
        }
        return new TypeRef(getKeYJavaType(componentType));
    }

    /**
     * Returns the declared type of the record component a type pattern lines up with.
     *
     * @param pattern the type pattern
     * @return the component type, or {@code null} if the pattern is not a component of a record
     *         pattern
     */
    private @Nullable ResolvedType recordComponentType(TypePatternExpr pattern) {
        Node current = pattern;
        while (current.getParentNode().isPresent()) {
            Node parent = current.getParentNode().get();
            if (parent instanceof RecordPatternExpr recordPattern) {
                NodeList<ComponentPatternExpr> patterns = recordPattern.getPatternList();
                for (int i = 0; i < patterns.size(); i++) {
                    if (patterns.get(i) == pattern) {
                        List<ResolvedFieldDeclaration> components =
                            recordComponents(recordPattern.getType());
                        return i < components.size() ? components.get(i).getType() : null;
                    }
                }
                return null;
            }
            current = parent;
        }
        return null;
    }

    /**
     * Returns the type of the value a type pattern variable refers to. For an ordinary type
     * pattern this is the declared pattern type; for {@code var} it is the type of the record
     * component the pattern lines up with.
     *
     * @param pattern the type pattern
     * @return the resolved type of the pattern variable's value
     */
    private @Nullable ResolvedType patternScopeType(TypePatternExpr pattern) {
        if (!pattern.getType().isVarType()) {
            return pattern.getType().resolve();
        }
        return recordComponentType(pattern);
    }

    private Pattern createRecordPattern(RecordPatternExpr recordPattern) {
        PositionInfo pi = createPositionInfo(recordPattern);
        List<Comment> c = createComments(recordPattern);
        TypeReference type = requireTypeReference(recordPattern.getType());
        NodeList<ComponentPatternExpr> patterns = recordPattern.getPatternList();
        List<ResolvedFieldDeclaration> components = recordComponents(recordPattern.getType());

        if (components.size() != patterns.size()) {
            return reportError(recordPattern,
                "Record pattern has " + patterns.size() + " component pattern(s), but "
                    + type.getKeYJavaType().getName() + " has " + components.size()
                    + " component(s)");
        }

        List<RecordPatternComponent> converted = new ArrayList<>(patterns.size());
        for (int i = 0; i < patterns.size(); i++) {
            ResolvedFieldDeclaration component = components.get(i);
            ComponentPatternExpr componentPattern = patterns.get(i);
            PositionInfo componentPi = createPositionInfo(componentPattern);
            List<Comment> componentComments = createComments(componentPattern);

            Pattern pattern;
            if (componentPattern instanceof MatchAllPatternExpr) {
                pattern = new AnyPattern(componentPi, componentComments, null, null);
            } else if (componentPattern instanceof TypePatternExpr typePattern) {
                pattern = createTypePattern(typePattern, component);
            } else if (componentPattern instanceof RecordPatternExpr nested) {
                pattern = createRecordPattern(nested);
            } else {
                return reportUnsupportedElement(componentPattern);
            }
            boolean generatedAccessor = hasGeneratedAccessor(component);
            if (!generatedAccessor) {
                return reportError(recordPattern,
                    "Record patterns over records with an explicit accessor are not supported "
                        + "yet: JLS 14.30.2 requires wrapping accessor failures in MatchException "
                        + "(component '" + component.getName() + "')");
            }
            converted.add(new RecordPatternComponent(componentPi, componentComments,
                new ProgramElementName(component.getName()),
                new TypeRef(getKeYJavaType(component.getType())), pattern, generatedAccessor));
        }
        return new RecordPattern(pi, c, type, ImmutableList.fromList(converted));
    }

    /**
     * Returns whether the accessor for the given record component was generated by the
     * transformation pipeline and therefore cannot throw. A record may declare its own accessor;
     * such an accessor can complete abruptly, and JLS 14.30.2 then requires a MatchException.
     * Until that is modelled, record patterns over such records are rejected at load time.
     *
     * <p>
     * Only the in-memory marker set by the pipeline counts; an annotation named {@code Generated}
     * is not trusted because user code can declare and write one as well.
     */
    private boolean hasGeneratedAccessor(ResolvedFieldDeclaration component) {
        var ast = component.toAst().orElse(null);
        var enclosing = ast == null ? null
                : ast.findAncestor(ClassOrInterfaceDeclaration.class).orElse(null);
        return enclosing != null && enclosing.getMethodsByName(component.getName()).stream()
                .anyMatch(method -> method.containsData(JavaTransformer.GENERATED_ACCESSOR));
    }

    /**
     * Returns the components of a record type in declaration order.
     *
     * <p>
     * Records are normalized to classes by the transformation pipeline. The generated component
     * fields are the first instance fields of the resulting class and keep the declaration order of
     * the record components, so the ordered instance fields are exactly the components. This
     * mirrors the field order that {@link RecordClassBuilder} produces.
     */
    private List<ResolvedFieldDeclaration> recordComponents(ReferenceType type) {
        ResolvedType resolved = type.resolve();
        if (!resolved.isReferenceType()) {
            return reportError(type, "A record pattern requires a record type, but " + type
                + " is not a reference type");
        }
        ResolvedReferenceTypeDeclaration declaration =
            resolved.asReferenceType().getTypeDeclaration().orElse(null);
        if (declaration == null) {
            return reportError(type, "Cannot resolve the record type " + type);
        }
        if (!isRecord(declaration)) {
            return reportError(type,
                "A record pattern requires a record type, but " + type + " is not a record");
        }
        return declaration.getDeclaredFields().stream()
                .filter(field -> !field.isStatic())
                .filter(field -> !isImplicitField(field.getName()))
                .toList();
    }

    /**
     * Checks whether a field of the normalized record class is an implicit field added by the
     * transformation pipeline rather than a record component.
     */
    private static boolean isImplicitField(String name) {
        return name.startsWith("<") || name.equals(PipelineConstants.IMPLICIT_ENCLOSING_THIS);
    }

    private static boolean isRecord(ResolvedReferenceTypeDeclaration declaration) {
        return declaration.toAst().map(ast -> ast instanceof RecordDeclaration
                || (ast instanceof ClassOrInterfaceDeclaration clazz && clazz.getExtendedTypes()
                        .stream()
                        .anyMatch(type -> "java.lang.Record".equals(type.getNameWithScope())
                                || "Record".equals(type.getNameAsString()))))
                .orElse(false);
    }

    /**
     * Checks whether a nested type pattern is unconditional for the type of the record component it
     * is matched against (JLS 14.30.3), i.e. whether every value of the component type matches the
     * pattern and the type test can be elided.
     */
    private static boolean isUnconditional(Type declaredType, ResolvedType componentType) {
        ResolvedType declared = declaredType.resolve();
        if (declared.isPrimitive() || componentType.isPrimitive()) {
            return declared.isPrimitive() && componentType.isPrimitive()
                    && declared.describe().equals(componentType.describe());
        }
        if (declared.isReferenceType() && componentType.isReferenceType()) {
            return declared.asReferenceType().isAssignableBy(componentType);
        }
        return false;
    }

    private static VariableSpecification specification(PositionInfo pi, List<Comment> c,
            IProgramVariable variable, TypeReference type) {
        return new VariableSpecification(pi, c, null, variable, 0, type.getKeYJavaType());
    }

    @Override
    public Object visit(IntegerLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new IntLiteral(pi, c, n.getValue());
    }

    @Override
    public Object visit(LabeledStmt n, Void arg) {
        Label id;
        if (n.getLabel().asString().startsWith("#")) {
            id = (ProgramSV) lookupSchemaVariable(n.getLabel());
        } else {
            id = createProgramElementName(n.getLabel());
        }
        Object stmt = accept(n.getStatement());
        return new LabeledStatement(id, (Statement) stmt,
            createPositionInfo(n));
    }

    @Override
    public Object visit(LongLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new LongLiteral(pi, c, n.getValue());
    }

    @Override
    public Object visit(MethodCallExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        if (n.getNameAsString().startsWith("\\")) {
            return handleSpecialFunctionInvocation(n, n.getNameAsString(), n.getArguments());
        }
        // Expression-position transformers have no grammar token; they parse as ordinary method
        // calls and are resolved through the expression registry. Every registered expression
        // transformer takes a single argument, so any other arity is rejected by the constructor
        // matching below (reported as a positioned parse error).
        final Class<? extends ProgramTransformer> expressionTransformer =
            ProgramTransformerRegistry.expressionByName(n.getNameAsString());
        if (expressionTransformer != null) {
            final List<Object> args = new ArrayList<>(n.getArguments().size());
            for (var a : n.getArguments()) {
                args.add(accept(a));
            }
            return instantiate(expressionTransformer, args, n);
        }

        checkInstanceMethodCall(n);

        MethodName name;
        if (n.getName().asString().startsWith("#")) {
            name = (MethodName) lookupSchemaVariable(n.getName().asString(), n.getName());
        } else {
            name = createProgramElementName(n.getName());
        }
        ReferencePrefix prefix = accepto(n.getScope());
        ImmutableList<Expression> args = map(n.getArguments());
        return new MethodReference(pi, c, prefix, name, args);
    }

    @Override
    public Object visit(MethodDeclaration n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);

        ImmutableList<TypeReference> t = map(n.getThrownExceptions());
        Throws thr = t.isEmpty() ? null : new Throws(null, null, t);
        boolean isInInterface = parentIsInterface(n);
        TypeReference returnType = requireTypeReference(n.getType());

        de.uka.ilkd.key.java.ast.declaration.MethodDeclaration md =
            new de.uka.ilkd.key.java.ast.declaration.MethodDeclaration(
                pi, c, map(n.getModifiers()),
                returnType,
                null,
                createProgramElementName(n.getName()),
                map(n.getParameters()),
                thr,
                accepto(n.getBody()),
                isInInterface, ImmutableList.fromList(getSpec(n)));

        ResolvedReferenceTypeDeclaration containing = getContainingClass(n).resolve();
        final HeapLDT heapLDT = typeConverter.getTypeConverter().getHeapLDT();
        Sort heapSort = heapLDT == null ? JavaDLTheory.ANY : heapLDT.targetSort();
        final KeYJavaType containerType = getKeYJavaType(new ReferenceTypeImpl(containing));
        // may be null for a void method
        ProgramMethod method = new ProgramMethod(md, containerType, returnType.getKeYJavaType(), pi,
            heapSort, heapLDT == null ? 1 : heapLDT.getAllHeaps().size() - 1);
        return addToMapping(n, method);
    }

    /**
     * Returns the prefix of an unqualified access to a field. The prefix is null for a static
     * field and for a field that is a member of the class containing the access. Otherwise the
     * field belongs to an enclosing class (JLS 15.11.1). The prefix is then the qualified this of
     * the innermost enclosing class that has the field as a member.
     *
     * @param access the unqualified field access
     * @param field the accessed field
     * @return the prefix, or null for an access through this
     */
    private @Nullable ReferencePrefix implicitFieldPrefix(NameExpr access,
            ResolvedFieldDeclaration field) {
        if (TransformationPipelineServices.isStatic(field)) {
            return null;
        }
        final var innermost =
            access.findAncestor(com.github.javaparser.ast.body.TypeDeclaration.class);
        if (innermost.isEmpty()) {
            return null;
        }
        final var path = TransformationPipelineServices.pathToTypeWithMember(innermost.get(),
            field.accessSpecifier(), field.declaringType().asReferenceType());
        return path.size() < 2 ? null
                : new ThisReference(new TypeRef(
                    getKeYJavaType(new ReferenceTypeImpl(path.getLast().resolve()))));
    }

    @Override
    public Object visit(NameExpr n, Void arg) {
        String name = n.getNameAsString();
        if (name.startsWith("#")) {
            return lookupSchemaVariable(n.getName());
        }
        if (name.startsWith("\\")) {
            return switch (name) {
                case "\\seq_empty" -> EmptySeqLiteral.INSTANCE;
                case "\\empty" -> EmptySetLiteral.LOCSET;
                default ->
                    throw new UnsupportedOperationException("Unknown JML constant '" + name + "'");
            };
        }

        ResolvedValueDeclaration target;
        try {
            target = n.resolve();
        } catch (UnsolvedSymbolException e) {
            // jmlparser's symbol solver does not put a pattern variable declared by an
            // instanceof precondition into the scope of the then/else branch or the branches of
            // ?: (JLS 6.3.1.1-6.3.1.4). Check this before falling back to a type reference: the
            // symbol solver can resolve the type of such a name even when it cannot resolve the
            // value declaration.
            TypePatternExpr pattern = findTypePatternInScope(n);
            if (pattern != null) {
                return (Expression) getPatternVariable(pattern, patternVariableType(pattern));
            }
            try {
                ResolvedType type = n.calculateResolvedType();
                KeYJavaType keyType = getKeYJavaType(type);
                return new TypeRef(keyType);
            } catch (UnsolvedSymbolException e1) {
                throw new ParserException("Cannot resolve '" + n + "'. No variable, field, or type "
                    + "with this name is in scope here (check for typos).",
                    JavaSourceLocations.locationFromNode(n));
            }
        }

        if (target.toAst().isEmpty()) {
            return reportUnsupportedElement(n);
        }

        Node ast = target.toAst().get();
        if (ast instanceof TypePatternExpr pattern) {
            // A use of a pattern variable resolves to the declaring TypePatternExpr; return the
            // variable that the pattern declaration created.
            return (Expression) getPatternVariable(pattern, patternVariableType(pattern));
        }
        // A field or local variable declaration can declare several variables.
        final VariableDeclarator decl = ast instanceof NodeWithVariables<?> declaration
                ? declaration.getVariables().stream()
                        .filter(v -> v.getNameAsString().equals(target.getName()))
                        .findFirst().orElseThrow()
                : null;
        // The declarator of an earlier declared variable is already present if
        // referencing a later initializer of the same declaration. In that case
        // we must not revisit the declaration itself.
        if ((decl == null || mapping.nodeToKeY(decl) == null) && mapping.nodeToKeY(ast) == null) {
            accept(ast);
        }
        final VariableSpecification spec;
        if (decl != null) {
            spec = (VariableSpecification) Objects.requireNonNull(mapping.nodeToKeY(decl));
        } else if (mapping.nodeToKeY(ast) instanceof VariableDeclaration declaration
                && declaration.getVariables().size() == 1) {
            spec = declaration.getVariables().get(0);
        } else {
            return reportUnsupportedElement(ast);
        }
        final IProgramVariable variable = spec.getProgramVariable();
        if (target.isField() && variable instanceof ProgramVariable pv && pv.isMember()) {
            checkFieldName(n, target.asField(), pv);
            return new FieldReference(createPositionInfo(n), createComments(n), pv,
                implicitFieldPrefix(n, target.asField()));
        }
        if (target.isField() && variable instanceof SchemaVariable sv) {
            return new SchematicFieldReference(sv, new ThisReference());
        }
        // a field that is not a member is created by JavaService::createContext
        return variable;
    }

    @Override
    public Object visit(NullLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new NullLiteral(pi, c);
    }

    @Override
    public Object visit(ObjectCreationExpr n, Void arg) {
        checkInnerClassCreation(n);
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ImmutableList<Expression> args = map(n.getArguments());
        TypeReference type = requireTypeReference(n.getType());

        ClassDeclaration decl = null;
        if (n.getAnonymousClassBody().isPresent()) {
            // TODO: Add pipeline step for anonymous classes
            ImmutableList<MemberDeclaration> bodies = map(n.getAnonymousClassBody().get());
            decl = new ClassDeclaration(pi, c, ImmutableList.of(), null, null,
                bodies, true, false, null, null,
                true, false, true, ImmutableList.of());
        }
        ReferencePrefix enclosingInstance =
            n.getScope().<ReferencePrefix>map(this::accept).orElse(null);
        return new New(pi, c, args, type, decl, enclosingInstance);
    }

    @Override
    public Object visit(PackageDeclaration n, Void arg) {
        if (n.getAnnotations().isNonEmpty()) {
            return reportUnsupportedElement(n);
        }

        mapping.registerPackageName(n.getName().asString());
        PackageReference ref = translatePackageReference(n.getName());
        return new PackageSpecification(ref);
    }

    private ReferencePrefix translatePackageReference(
            com.github.javaparser.ast.expr.Expression name) {
        if (name.isFieldAccessExpr()) {
            FieldAccessExpr fa = name.asFieldAccessExpr();
            ProgramElementName pen = createProgramElementName(fa.getName());
            ReferencePrefix inner = translatePackageReference(fa.getScope());
            return new PackageReference(pen, inner);
        } else if (name.isNameExpr()) {
            NameExpr n = name.asNameExpr();
            ProgramElementName pen = createProgramElementName(n.getName());
            return new PackageReference(pen, null);
        }
        throw new IllegalArgumentException("Unexpected expression type: " + name.getClass());
    }

    @NonNull
    private PackageReference translatePackageReference(Name name) {
        // Translate recursively since PackageReference and Name are ordered differently
        ProgramElementName pen = new ProgramElementName(name.getIdentifier(),
            createComments(name).toArray(Comment[]::new));
        PackageReference inner =
            name.getQualifier().map(this::translatePackageReference).orElse(null);
        return new PackageReference(pen, inner);
    }

    private static ReferencePrefix convertScopeToReferencePrefix(ClassOrInterfaceType scope) {
        SimpleName name = scope.getName();
        ReferencePrefix inner =
            scope.getScope().map(JP2KeYVisitor::convertScopeToReferencePrefix).orElse(null);
        return new PackageReference(createProgramElementName(name), inner);
    }

    private @NonNull Object getKeYJavaType(ClassOrInterfaceType type) {
        if (type.getName().asString().startsWith("#")) {
            return lookupSchemaVariable(type.asString(), type);
        }
        ReferencePrefix prefix =
            type.getScope().map(JP2KeYVisitor::convertScopeToReferencePrefix).orElse(null);
        ProgramElementName name = createProgramElementName(type.getName());
        KeYJavaType resolvedType = getKeYJavaType(type.resolve());
        ImmutableList<Annotation> annots = map(type.getAnnotations());
        return new TypeRef(name, annots, 0, prefix, resolvedType);
    }

    private ParameterDeclaration visitNoMap(Parameter n) {
        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> modifiers =
            map(n.getModifiers());
        boolean va = n.isVarArgs();
        // Var arg expects an array type later on but JP gives us "normal" type
        TypeReference type;
        if (va) {
            ArrayType at = new ArrayType(n.getType());
            at.setParentNode(n);
            type = accept(at);
        } else {
            type = accept(n.getType());
        }
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        IProgramVariable pv;
        if (n.getName().toString().startsWith("#")) {
            pv = (IProgramVariable) lookupSchemaVariable(n.getName());
        } else {
            ProgramElementName name = VariableNamer.parseName(n.getName().asString());
            pv = new LocationVariable(name, type, n.isFinal());
        }
        VariableSpecification spec =
            new VariableSpecification(pi, c, null, pv, 0, type.getKeYJavaType());
        boolean isInInterface = parentIsInterface(n);
        return new ParameterDeclaration(ImmutableList.of(spec), pi, c, modifiers,
            type, isInInterface, va);
    }

    @Override
    public Object visit(Parameter n, Void arg) {
        ParameterDeclaration param = visitNoMap(n);
        return addToMapping(n, param);
    }

    @Override
    public TypeReference visit(PrimitiveType n, Void arg) {
        ImmutableList<Annotation> annots = map(n.getAnnotations());
        return new TypeRef(getKeYJavaType(n.resolve()), annots, 0);
    }

    @Override
    public Object visit(Name n, Void arg) {
        if (n.getIdentifier().startsWith("#")) {
            return lookupSchemaVariable(n.getIdentifier(), n);
        }

        // TODO javaparser Is this the correct translation for an arbitrary fqdn?
        return new LocationVariable(new ProgramElementName(n.getIdentifier()), (Sort) null);
    }

    @Override
    public Object visit(SimpleName n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ArrayType n, Void arg) {
        try {
            n.resolve();
        } catch (IllegalStateException e) {
            System.out.println(e);
        }

        ImmutableList<Annotation> annots = map(n.getAnnotations());
        return new TypeRef(getKeYJavaType(n.resolve()), annots, 0);
    }

    @Override
    public Object visit(ArrayCreationLevel n, Void arg) {
        return this.<Expression>accepto(n.getDimension());
    }

    @Override
    public Object visit(IntersectionType n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(UnionType n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ReturnStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Expression expr = accepto(n.getExpression());
        return new Return(expr, pi, c);
    }

    @Override
    public Object visit(StringLiteralExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new StringLiteral(pi, c, '"' + n.getValue() + '"');
    }

    @Override
    public Object visit(SuperExpr n, Void arg) {
        if (isInStaticContext(n)) {
            reportError(n, "'super' cannot be referenced from a static context.");
        }
        if (isInConstructorInvocation(n)) {
            ResolvedReferenceTypeDeclaration object = classOfSuperObject(n);
            if (object != null) {
                rejectInConstructorInvocation(n, "'super'",
                    cls -> cls.getQualifiedName().equals(object.getQualifiedName()));
            }
        }
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ReferencePrefix path = null;
        if (n.getTypeName().isPresent()) {
            final Name qualifier = n.getTypeName().get();
            if (qualifier.asString().startsWith("#")) {
                path = (ReferencePrefix) lookupSchemaVariable(qualifier.asString(), n);
            } else {
                path = new TypeRef(getKeYJavaType(qualifierType(n, qualifier)));
            }
        }
        return new SuperReference(path, pi, c);
    }

    /**
     * Returns the class whose object a {@code super} expression refers to (JLS 25, 15.11.2,
     * 15.12.1). For {@code T.super} with a class {@code T} this is {@code T}. For {@code super}
     * and for {@code I.super} with an interface {@code I} this is the innermost enclosing class.
     */
    private static @Nullable ResolvedReferenceTypeDeclaration classOfSuperObject(SuperExpr n) {
        if (n.getTypeName().isPresent() && !n.getTypeName().get().asString().startsWith("#")) {
            ResolvedType type = qualifierType(n, n.getTypeName().get());
            if (type.isReferenceType()) {
                Optional<ResolvedReferenceTypeDeclaration> named =
                    type.asReferenceType().getTypeDeclaration();
                if (named.isPresent() && named.get().isClass()) {
                    return named.get();
                }
            }
        }
        return innermostEnclosingClass(n, cls -> true);
    }

    /** Returns the type that the qualifier {@code T} of {@code T.super} names. */
    private static ResolvedType qualifierType(SuperExpr n, Name qualifier) {
        final ClassOrInterfaceType type =
            StaticJavaParser.parseClassOrInterfaceType(qualifier.asString());
        type.setParentNode(n);
        return type.resolve();
    }

    @Override
    public Object visit(SwitchEntry n, Void arg) {
        return convertSwitchEntry(n, false);
    }

    /**
     * Converts one entry of a switch statement or switch expression.
     *
     * @param n the parsed entry
     * @param expressionForm whether the entry belongs to a switch expression; then an arrow arm
     *        value becomes a {@code yield} statement
     * @return the branches of the entry
     */
    private List<Branch> convertSwitchEntry(SwitchEntry n, boolean expressionForm) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ImmutableList<Statement> body;
        if (expressionForm && n.getType() == SwitchEntry.Type.EXPRESSION) {
            body = ImmutableList.of(new Yield(n.getStatements().isEmpty() ? null
                    : (Expression) accept(n.getStatements().get(0)),
                pi, c));
        } else {
            body = map(n.getStatements());
        }

        List<Pattern> patterns = new ArrayList<>();
        List<Expression> constants = new ArrayList<>();
        for (com.github.javaparser.ast.expr.Expression label : n.getLabels()) {
            if (label instanceof PatternExpr pattern) {
                patterns.add(createPattern(pattern));
            } else {
                constants.add(accept(label));
            }
        }
        if (!patterns.isEmpty() && !constants.isEmpty()) {
            return reportError(n, "Switch labels mixing patterns and constants are not supported");
        }

        List<Branch> result = new ArrayList<>();
        if (!patterns.isEmpty()) {
            Expression guard = n.getGuard().map(g -> (Expression) accept(g)).orElse(null);
            result.add(new PatternCase(pi, c, ImmutableList.fromList(patterns), guard, body));
        } else {
            // TODO javaparser we currently multiply the branches
            for (Expression expr : constants) {
                result.add(new Case(expr, body, pi, c));
            }
        }
        if (n.isDefault()) {
            // also covers the 'case null, default' form: the null label is one of the constants
            result.add(new Default(body, pi, c));
        }
        if (result.isEmpty()) {
            result.add(new Default(body, pi, c));
        }
        return result;
    }

    @Override
    public Object visit(SwitchStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Expression expr = accept(n.getSelector());
        ImmutableList<Branch> branches = flatMap(n.getEntries());
        return new Switch(pi, c, expr, branches);
    }

    @Override
    public Object visit(SynchronizedStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new SynchronizedBlock(pi, c, accept(n.getExpression()), accept(n.getBody()), null,
            0);
    }

    @Override
    public Object visit(ThisExpr n, Void arg) {
        if (isInStaticContext(n)) {
            reportError(n, "'this' cannot be referenced from a static context.");
        }
        if (isInConstructorInvocation(n)) {
            String self = n.resolve().getQualifiedName();
            ExplicitConstructorInvocationStmt invocation =
                findConstructorInvocation(n, cls -> cls.getQualifiedName().equals(self));
            if (invocation != null) {
                if (n.getParentNode().orElse(null) instanceof FieldAccessExpr access
                        && access.getScope() == n && isEarlyFieldAssignment(access, invocation)) {
                    reportEarlyFieldAssignment(access, access.getNameAsString());
                }
                reportInConstructorInvocation(n, "'this'", invocation);
            }
        }
        ReferencePrefix prefix = null;
        if (n.typeName() != null) {
            final String qualifier = n.typeName().asString();
            if (qualifier.startsWith("#")) {
                prefix = (ReferencePrefix) lookupSchemaVariable(qualifier, n);
            } else {
                prefix = new TypeRef(
                    getKeYJavaType(new ReferenceTypeImpl(n.resolve().asReferenceType())));
            }
        }
        return new ThisReference(createPositionInfo(n), createComments(n), prefix);
    }

    @Override
    public Object visit(ThrowStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Expression expr = accept(n.getExpression());
        return new Throw(expr, pi, c);
    }

    @Override
    public Object visit(TryStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        StatementBlock body = accept(n.getTryBlock());
        ImmutableList<Branch> branches = map(n.getCatchClauses());
        if (n.getFinallyBlock().isPresent()) {
            StatementBlock block = accept(n.getFinallyBlock().get());
            Finally fin = new Finally(block);
            List<Branch> list = branches.toList();
            list.add(fin);
            branches = ImmutableList.fromList(list);
        }
        return new Try(pi, c, body, branches, null, 0);
    }


    @Override
    public Object visit(UnaryExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        if (n.getOperator() == UnaryExpr.Operator.MINUS) {
            com.github.javaparser.ast.expr.Expression expr = n.getExpression();
            if (expr instanceof IntegerLiteralExpr lit) {
                Number num = lit.asNumber();
                if (num instanceof Long) {
                    if (-num.longValue() != (long) Integer.MIN_VALUE) {
                        return reportUnsupportedElement(n);
                    }
                    return new IntLiteral(pi, c, Integer.MIN_VALUE);
                }
                return new IntLiteral(pi, c, -num.intValue());
            }
            if (expr instanceof LongLiteralExpr lit) {
                return new LongLiteral(pi, c, -lit.asNumber().longValue());
            }
            return new UnaryOperator(pi, c, NEGATIVE, accept(expr));
        }

        Expression child = accept(n.getExpression());

        return switch (n.getOperator()) {
            case PLUS -> new UnaryOperator(pi, c, UnaryOperatorKind.POSITIVE, child);
            case MINUS -> new UnaryOperator(pi, c, NEGATIVE, child);
            case LOGICAL_COMPLEMENT ->
                new UnaryOperator(pi, c, UnaryOperatorKind.LOGICAL_NOT, child);
            case BITWISE_COMPLEMENT ->
                new UnaryOperator(pi, c, UnaryOperatorKind.BINARY_NOT, child);
            case PREFIX_INCREMENT -> new UnaryAssignment(pi, c, PRE_INCREMENT, child);
            case PREFIX_DECREMENT -> new UnaryAssignment(pi, c, PRE_DECREMENT, child);
            case POSTFIX_INCREMENT -> new UnaryAssignment(pi, c, POST_INCREMENT, child);
            case POSTFIX_DECREMENT -> new UnaryAssignment(pi, c, POST_DECREMENT, child);
        };
    }

    @Override
    public Object visit(UnknownType n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(VariableDeclarationExpr n, Void arg) {
        ProgramElement existing = mapping.nodeToKeY(n);
        if (existing != null) {
            return existing;
        }
        TypeReference type = requireTypeReference(n.getVariable(0).getType());
        ArrayList<VariableSpecification> varsList =
            new ArrayList<VariableSpecification>(n.getVariables().size());
        for (VariableDeclarator v : n.getVariables()) {
            varsList.add(visitVariableSpecification(type, v, n));
        }
        ImmutableList<VariableSpecification> vars = ImmutableList.fromList(varsList);
        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> modifiers =
            map(n.getModifiers());
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        boolean isInInterface = parentIsInterface(n);
        return addToMapping(n,
            new LocalVariableDeclaration(pi, c, modifiers, type, isInInterface, vars));
    }


    private VariableSpecification visitVariableSpecification(TypeReference type,
            VariableDeclarator v,
            NodeWithModifiers<?> modifiers) {
        PositionInfo pi = createPositionInfo(v);
        List<Comment> c = createComments(v);
        Expression init = accepto(v.getInitializer());
        IProgramVariable pv;
        if (v.getNameAsString().startsWith("#")) {
            pv = (IProgramVariable) lookupSchemaVariable(v.getNameAsString(), v);
        } else {
            ProgramElementName name = VariableNamer.parseName(v.getNameAsString());
            pv = new LocationVariable(name, type, modifiers.hasModifier(JML_GHOST),
                modifiers.hasModifier(FINAL));
        }

        return addToMapping(v,
            new VariableSpecification(pi, c, init, pv, 0, type.getKeYJavaType()));
    }

    /**
     * Returns the value of a static constant variable (JLS 4.12.4) as a literal of its type, or
     * null for any other variable.
     */
    private @Nullable Literal getCompileTimeConstantInitializer(FullVariableDeclarator spec) {
        if (!spec.isFinal || !spec.isStatic) {
            return null;
        }
        return evaluator.valueOf(spec.decl).map(JP2KeYVisitor::toLiteral).orElse(null);
    }

    private static Literal toLiteral(Object value) {
        return switch (value) {
            case Boolean b -> BooleanLiteral.getBooleanLiteral(b);
            case Character c -> new CharLiteral(c);
            case Long l -> new LongLiteral(l);
            case Float f -> new FloatLiteral(f);
            case Double d -> new DoubleLiteral(d);
            case String s -> new StringLiteral(StringLiteral.quote(s));
            default -> new IntLiteral(((Number) value).intValue());
        };
    }

    /**
     * this is needed by #convert(FieldSpecification).
     */
    private ProgramVariable getProgramVariableForFieldSpecification(FullVariableDeclarator decl) {
        ProgramVariable pv = fieldSpecificationMapping.get(decl);

        if (pv != null) {
            return pv;
        }
        VariableDeclarator spec = decl.decl;
        ProgramElement varSpec = mapping.nodeToKeY(spec);
        if (varSpec == null) {
            Type t = spec.getType();
            var containing = (com.github.javaparser.ast.body.TypeDeclaration) findParent(spec,
                n -> n instanceof ClassOrInterfaceDeclaration
                        || n instanceof AnnotationDeclaration)
                    .orElseThrow();

            ReferenceTypeImpl refType = new ReferenceTypeImpl(containing.resolve());
            final ProgramElementName pen =
                new ProgramElementName(spec.getName().asString(),
                    (String) containing.getFullyQualifiedName().orElseThrow());

            final Literal compileTimeConstant = getCompileTimeConstantInitializer(decl);

            if (compileTimeConstant == null) {
                pv = new LocationVariable(pen, requireTypeReference(t),
                    getKeYJavaType(refType), decl.isStatic, decl.isModel,
                    decl.isGhost, decl.isFinal);
            } else {
                pv = new ProgramConstant(pen, requireTypeReference(t),
                    getKeYJavaType(refType), decl.isStatic,
                    compileTimeConstant);
            }
        } else {
            pv = (ProgramVariable) ((VariableSpecification) varSpec).getProgramVariable();
        }
        fieldSpecificationMapping.put(decl, pv);

        assert pv != null;
        return pv;
    }

    private static Optional<Node> findParent(Node node, Predicate<Node> filter) {
        Optional<Node> n = Optional.of(node);
        while (n.isPresent() && !filter.test(n.get())) {
            n = n.get().getParentNode();
        }
        return n;
    }

    private FieldSpecification visitFieldSpecification(FullVariableDeclarator v) {
        PositionInfo pi = createPositionInfo(v.decl);
        List<Comment> c = createComments(v.decl);
        Expression init = accepto(v.decl.getInitializer());
        KeYJavaType type = getKeYJavaType(v.decl.getType().resolve());
        ProgramVariable pv = getProgramVariableForFieldSpecification(v);
        return new FieldSpecification(pi, c, init, pv, 0, type);
    }

    @Override
    public Object visit(VariableDeclarator n, Void arg) {
        // Only allowed inside VariableDeclarationExpr which is handled above
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(VoidType n, Void arg) {
        ImmutableList<Annotation> annots = map(n.annotations());
        return new TypeRef(getKeYJavaType(ResolvedVoidType.INSTANCE), annots, 0);
    }

    @Override
    public Object visit(WhileStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Guard guard = new Guard((Expression) accept(n.getCondition()));
        Statement body = accept(n.getBody());
        List<TextualJMLConstruct> loopSpecs = new ArrayList<>();
        loopSpecs.addAll(getLoopSpec(n)); // loop invariants
        loopSpecs.addAll(getSpec(n)); // loop contracts
        return new While(pi, c, guard, body, loopSpecs);
    }

    @Override
    public Object visit(ImportDeclaration n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);

        if (n.isStatic()) {
            return reportUnsupportedElement(n);
        }

        if (n.isAsterisk()) {
            // TODO javaparser Class.* works as well
            PackageReference ref = translatePackageReference(n.getName());
            return new Import(ref, pi, c);
        } else {
            // TODO: is the lookup correct? Seems to work in small examples ...
            String typename = n.getName().asString();
            KeYJavaType kjt = typeConverter.getKeYJavaType(typename);
            TypeReference typeRef = new TypeRef(kjt);
            return new Import(typeRef, n.isAsterisk(), pi, c);
        }
    }

    @Override
    public Object visit(Modifier n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Modifier.Keyword k = n.getKeyword();

        if (!(k instanceof Modifier.DefaultKeyword)) {
            reportUnsupportedElement(n);
            return null;
        }

        var kind = ModifierKind.valueOf(
            ((Modifier.DefaultKeyword) k).name());
        if (kind == null) {
            reportUnsupportedElement(n);
        }
        return new de.uka.ilkd.key.java.ast.declaration.Modifier(pi, c, kind);
    }


    // region ccatch
    @Override
    public Object visit(KeyCcatchBreak n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        CcatchNonstandardParameterDeclaration param;
        if (n.getLabel().isPresent()) {
            if (n.getLabel().get().asString().equals("*")) {
                param = new CcatchBreakWildcardParameterDeclaration(pi, c);
            } else {
                Label label = nameToLabel(n.getLabel());
                param = new CcatchBreakLabelParameterDeclaration(pi, c, label);
            }
        } else {
            param = new CcatchBreakParameterDeclaration(pi, c);
        }
        StatementBlock block = accepto(n.getBlock());
        return new Ccatch(pi, c, null, param, block);
    }

    @Override
    public Object visit(KeyCcatchContinue n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        CcatchNonstandardParameterDeclaration param;
        if (n.getLabel().isPresent()) {
            if (n.getLabel().get().asString().equals("*")) {
                param = new CcatchContinueWildcardParameterDeclaration(pi, c);
            } else {
                Label label = nameToLabel(n.getLabel());
                param = new CcatchContinueLabelParameterDeclaration(pi, c, label);
            }
        } else {
            param = new CcatchContinueParameterDeclaration(pi, c);
        }
        StatementBlock block = accepto(n.getBlock());
        return new Ccatch(pi, c, null, param, block);
    }

    @Override
    public Object visit(KeyCcatchParameter n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        // reportUnsupportedElement(n);
        TypeReference typeRef = (TypeReference) n.getParameter().get().getType().accept(this, arg);

        ParameterDeclaration parameter;
        if (n.getParameter().get().getNameAsString().startsWith("#")) {
            ProgramSV name = (ProgramSV) lookupSchemaVariable(n.getParameter().get().getName());
            VariableSpecification v = new VariableSpecification(name);
            parameter = new ParameterDeclaration(
                new de.uka.ilkd.key.java.ast.declaration.Modifier[0],
                typeRef, v, false);
        } else {
            parameter = accept(n.parameter());
        }

        StatementBlock body = n.getBlock().isEmpty()
                ? new StatementBlock()
                : (StatementBlock) n.getBlock().get().accept(this, arg);
        return new Ccatch(pi, c, parameter, null, body);
    }

    public MetaSpace docSpace() {
        return services.getNamespaces().docs();
    }

    @Override
    public Object visit(KeyCcatchReturn n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        var c = createComments(n);
        CcatchNonstandardParameterDeclaration param;
        if (n.getParameter().isPresent()) {
            ParameterDeclaration delegate = accept(n.getParameter().get());
            param = new CcatchReturnValParameterDeclaration(pi, c, delegate);
        } else {
            param = new CcatchReturnParameterDeclaration(pi, c);
        }
        StatementBlock block = accepto(n.getBlock());
        return new Ccatch(pi, c, null, param, block);
    }

    @Override
    public Object visit(KeyCatchAllStmt n, Void arg) {
        // TODO
        return reportUnsupportedElement(n);
    }
    // endregion

    @Override
    public Object visit(KeyEscapeExpression n, Void arg) {
        return handleSpecialFunctionInvocation(n, n.getCallee().asString(),
            n.getArguments().orElse(new NodeList<>()));
    }

    public Object handleSpecialFunctionInvocation(Node n, String name,
            NodeList<com.github.javaparser.ast.expr.Expression> arguments) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);

        final var PREFIX = "\\dl_DEFAULT_VALUE_";
        final String DEFVALUE = "@defaultValue(";

        if (name.startsWith(PREFIX)) { // handle default value resolution
            String sortName = name.substring(PREFIX.length()).trim();
            Sort sort = services.getNamespaces().sorts().lookup(sortName);
            if (sort == null) {
                return reportError(n, format(
                    "Requested to find the default value of an unknown sort '%s'.", sortName));
            }

            String doc = services.getNamespaces().docs().findDocumentation(sort);
            String origin = services.getNamespaces().docs().findOrigin(sort);
            if (doc == null) {
                return reportError(n,
                    format("Requested to find the default value for the sort '%s', " +
                        "which does not have a documentary comment. The sort is defined at %s. ",
                        sortName, origin));
            }

            int pos = doc.indexOf(DEFVALUE);
            if (pos >= 0) {
                int start = doc.indexOf('(', pos) + 1;
                int closing = doc.indexOf(')', pos);

                if (closing < 0) {
                    return reportError(n,
                        format(
                            "Forgotten closing parenthesis on @defaultValue annotation for sort '%s' in '%s'",
                            sortName, origin));
                }

                // set this as the function name, as the user had written \dl_XXX
                name = doc.substring(start, closing);
            } else {
                return reportError(n,
                    format("Could not infer the default value for the given sort '%s'. " +
                        "The sort found was as '%s' and the sort's documentation is '%s'. " +
                        "Did you forget @defaultValue(XXX) in the documentation?",
                        sortName, sort, doc));
            }
        }

        ImmutableList<Expression> args = map(arguments);

        var fn = switch (name) {
            case "\\all_objects" -> AllObjects;
            case "\\all_fields" -> AllFields;
            case "\\intersect" -> Intersect;
            case "\\set_union" -> SetUnion;
            case "\\singleton" -> Singleton;
            case "\\set_minus" -> SetMinus;
            case "\\seq_sub" -> SeqSub;
            case "\\seq_reverse" -> SeqReverse;
            case "\\seq_singleton" -> SeqSingleton;
            case "\\seq_length" -> SeqLength;
            case "\\indexOf" -> SeqIndexOf;
            case "\\seq_concat" -> SeqConcat;
            case "\\seq_get" -> SeqGet;
            case "\\seq_upd" -> SeqPut;
            default -> null;
        };

        if (fn != null) {
            return new LogicFunctionalOperator(pi, c, fn, args);
        }

        if (name.startsWith("\\dl_")) {
            name = name.substring(4);
        }

        Function named =
            services.getNamespaces().functions()
                    .lookup(new org.key_project.logic.Name(name));
        if (named == null) {
            return reportError(n, format(
                "In an embedded DL expression, %s is not a known DL function name.", name));
        }
        return new DLEmbeddedExpression(pi, c, (JFunction) named, args);
    }

    private ImmutableList<Expression> map(
            Optional<NodeList<com.github.javaparser.ast.expr.Expression>> arguments) {
        return arguments.<ImmutableList<Expression>>map(this::map)
                .orElseGet(ImmutableList::of);
    }

    @Override
    public Object visit(KeyExecStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        var c = createComments(n);
        StatementBlock body = accept(n.getExecBlock());
        ImmutableList<Branch> branches = map(n.getBranches());
        return new Exec(pi, c, body, branches, null, 0);
    }

    @Override
    public Object visit(KeyExecutionContext n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        TypeReference classContext = requireTypeReference(n.getContext());
        ReferencePrefix runtimeInstance = accepto(n.getInstance());
        IProgramMethod methodContext =
            resolveMethodSignature(classContext.getKeYJavaType(), n.getSignature(),
                classContext.getKeYJavaType());
        if (methodContext == null) {
            return reportError(n, "Failed to resolve method");
        }
        return new ExecutionContext(pi, c, classContext, runtimeInstance, methodContext);
    }

    @Override
    public Object visit(KeyLoopScopeBlockStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        StatementBlock body = accept(n.getBlock());
        IProgramVariable indexPV = accept(n.getIndexPV());
        return new LoopScopeBlock(pi, c, indexPV, body, null, 0);
    }

    @Override
    public Object visit(KeyMergePointStmt n, Void arg) {
        var pi = createPositionInfo(n);
        List<Comment> c = createComments(n);

        if (n.containsData(MarkerStatementHelper.KEY_MERGE_POINT)) {
            // IProgramVariable expr = accept(n.getExpr());
            var loc = new LocationVariable(
                services.getVariableNamer().getTemporaryNameProposal("x"),
                services.getNamespaces().sorts().lookup("boolean"));
            TextualJMLMergePointDecl a = n.getData(MarkerStatementHelper.KEY_MERGE_POINT);
            return new MergePointStatement(pi, c, a, loc);
        } else {
            IProgramVariable expr = accept(n.getExpr());
            return new MergePointStatement(pi, c, null, expr);
        }
    }

    @Override
    public Object visit(KeyMethodBodyStatement n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);

        MethodReference methodReference = accept(n.getExpr());
        TypeReference bodySource = requireTypeReference(n.getSource());
        IProgramVariable resultVar =
            n.getName().map(it -> {
                // Get a PV where possible, then try SV
                IProgramVariable pv = services.getNamespaces().programVariables()
                        .lookup(new org.key_project.logic.Name(it.getIdentifier()));
                if (pv != null)
                    return pv;
                return (IProgramVariable) lookupSchemaVariable(it);
            }).orElse(null);
        return new MethodBodyStatement(pi, c, resultVar, bodySource, methodReference);
    }

    @Override
    public Object visit(KeyMethodCallStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        IProgramVariable resultVar = accepto(n.getName());
        StatementBlock body = accept(n.getBlock());
        IExecutionContext execContext = accept(n.getContext());
        return new MethodFrame(resultVar, execContext, body, pi, c);
    }

    @Override
    public Object visit(KeyMethodSignature n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Nullable
    private IProgramMethod resolveMethodSignature(KeYJavaType type, KeyMethodSignature sig,
            KeYJavaType context) {
        final String name = sig.getName().asString();
        final ImmutableList<TypeReference> params = map(sig.getParamTypes());
        List<KeYJavaType> paramTypes = params.stream().map(TypeReference::getKeYJavaType).toList();
        return services.getJavaInfo().getProgramMethod(type, name, paramTypes, context);
    }

    @Override
    public Object visit(KeyTransactionStmt n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        return new TransactionStatement(pi, c, n.getType());
    }

    @Override
    public Object visit(KeyContextStatementBlock n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        IExecutionContext execContext;
        if (n.getContext().isPresent()) {
            execContext = accepto(n.getContext());
        } else if (n.getTr().isPresent() || n.getSignature().isPresent()
                || n.getExpression().isPresent()) {
            if (n.getTr().isEmpty() || n.getSignature().isEmpty()) {
                return reportError(n, "No context type or method signature given");
            }
            KeyMethodSignatureSV signature = n.getSignature().get();
            PositionInfo execPi = createPositionInfo(signature);
            List<Comment> execC = createComments(signature);
            TypeReference classContext = requireTypeReference(n.getTr().get());
            ReferencePrefix runtimeInstance = accepto(n.getExpression());
            IProgramMethod methodContext = accept(signature);
            execContext =
                new ExecutionContext(execPi, execC, classContext, runtimeInstance, methodContext);
        } else {
            execContext = null;
        }
        /*
         * TODO
         * if(execContext==null) {
         * //ExecutionContext Context: #t (program Type)##pm (program ProgramMethod) Instance: #v
         * (program Variable)
         * var t = lookupSchemaVariable("t", n); //type
         * var pm = lookupSchemaVariable("pm", n); // program method
         * var v = lookupSchemaVariable("v", n); // program var
         * execContext = new ExecutionContext((TypeReference) t, (IProgramMethod) pm,
         * (ReferencePrefix) v);
         * }
         */

        ImmutableList<? extends Statement> body = map(n.getStatements());
        return new ContextStatementBlock(pi, c, body, execContext);
    }

    @Override
    public Object visit(KeyExpressionSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public Object visit(KeyMetaConstruct n, Void arg) {
        final String kind = n.getKind();
        final Class<? extends ProgramTransformer> transformer =
            ProgramTransformerRegistry.byName(kind);
        if (transformer == null) {
            return reportError(n, "Program meta construct " + kind + " unknown or unsupported.");
        }
        // One child per comma-separated argument: bare schema variables resolve to
        // SchemaVariables, statements and expressions are converted as usual.
        final ImmutableList<Object> converted = map(n.getChildren());
        final List<Object> args = new ArrayList<>(converted.size());
        for (Object a : converted) {
            args.add(a);
        }
        return instantiate(transformer, args, n);
    }

    @Override
    public Object visit(KeyMetaConstructType n, Void arg) {
        final Class<? extends ProgramTransformer> transformer =
            ProgramTransformerRegistry.expressionByName(n.getKind());
        if (transformer == null) {
            return reportError(n,
                "Program meta construct " + n.getKind() + " unknown or unsupported.");
        }
        final List<Object> args = new ArrayList<>(1);
        args.add(accept(n.getExpr()));
        return instantiate(transformer, args, n);
    }


    @Override
    public Object visit(KeyPassiveExpression n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        // TODO javaparser weigl remove after fix of
        // https://github.com/wadoon/key-javaparser/issues/2
        n.getExpr().setParentNode(n);
        return new PassiveExpression(pi, c, accept(n.getExpr()));
    }

    // region Unsupported AST Classes
    @Override
    public Object visit(LocalClassDeclarationStmt n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(LocalRecordDeclarationStmt n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(TypeParameter n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(AnnotationDeclaration n, Void arg) {
        final var ref = new ReferenceTypeImpl(n.resolve());
        KeYJavaType kjt = createOrCachedKeyJavaType(ref);

        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        ProgramElementName name = createProgramElementName(n.getName());
        ProgramElementName fullName = new ProgramElementName(n.getFullyQualifiedName().get());
        boolean isLibrary = mapping.isParsingLibraries();
        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> modArray =
            map(n.getModifiers());
        ImmutableList<MemberDeclaration> members = map(n.getMembers());
        boolean parentIsInterface = false;

        TypeDeclaration td = new AnnotationInterfaceDeclaration(
            pi, c, modArray, name, fullName, members,
            parentIsInterface, isLibrary, getClassSpec(n));

        kjt.setJavaType(td);
        mapping.registerType(ref, kjt);
        return addToMapping(n, td);
    }

    @Override
    public Object visit(AnnotationMemberDeclaration n, Void arg) {
        ProgramElement existing = mapping.nodeToKeY(n);
        if (existing != null) {
            return existing;
        }

        TypeReference typeRef = requireTypeReference(n.getType());
        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> modifiers =
            map(n.getModifiers());
        ProgramElementName name = createProgramElementName(n.getName());
        var decl = new AnnotationInterfaceMemberDeclaration(typeRef, name, modifiers);
        return addToMapping(n, decl);
    }

    @Override
    public Object visit(ClassExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        TypeReference rt = requireTypeReference(n.getType());
        return new MetaClassReference(pi, c, rt);
    }

    @Override
    public Object visit(EnumConstantDeclaration n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(EnumDeclaration n, Void arg) {
        // Important: get the kjt of n.resolve() and setKeYJavaType with the resulting KeY
        // declaration
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(TraditionalJavadocComment n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(MarkerAnnotationExpr n, Void arg) {
        final var ref = new ReferenceTypeImpl(n.resolve());
        var kjt = createOrCachedKeyJavaType(ref);
        return new MarkerAnnotation(kjt);
    }

    @Override
    public Object visit(NormalAnnotationExpr n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(SingleMemberAnnotationExpr n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(MemberValuePair n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(WildcardType n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(LambdaExpr n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(MethodReferenceExpr n, Void arg) {
        return reportUnsupportedElement(n);
    }


    @Override
    public Object visit(ModuleDeclaration n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ModuleRequiresDirective n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ModuleExportsDirective n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ModuleProvidesDirective n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ModuleUsesDirective n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ModuleOpensDirective n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(UnparsableStmt n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(ReceiverParameter n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(VarType n, Void arg) {
        var kjt = getKeYJavaType(n.resolve());
        ImmutableList<Annotation> annots = map(n.getAnnotations());
        return new TypeRef(kjt, annots, 0);
    }

    @Override
    public Object visit(SwitchExpr n, Void arg) {
        PositionInfo pi = createPositionInfo(n);
        List<Comment> c = createComments(n);
        Expression selector = accept(n.getSelector());
        if (!hasDefaultArm(n)) {
            return reportError(n, "Switch expressions require a 'default' arm; "
                + "exhaustiveness is not analysed yet");
        }
        List<Branch> branches = new ArrayList<>();
        for (SwitchEntry entry : n.getEntries()) {
            branches.addAll(convertSwitchEntry(entry, true));
        }
        return new SwitchExpression(pi, c, selector, ImmutableList.fromList(branches));
    }

    private static boolean hasDefaultArm(SwitchExpr n) {
        for (SwitchEntry entry : n.getEntries()) {
            if (entry.isDefault() || entry.getLabels().isEmpty()) {
                return true;
            }
        }
        return false;
    }

    @Override
    public Object visit(YieldStmt n, Void arg) {
        return new Yield(accept(n.getExpression()), createPositionInfo(n), createComments(n));
    }

    @Override
    public Object visit(TextBlockLiteralExpr n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(RecordPatternExpr n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(TypePatternExpr n, Void arg) {
        // A name expression in the scope of a pattern resolves to this node, so the declaration
        // is built here; the variable is shared with the declaring InstanceOfExpr.
        TypeRef type = accept(n.getType());

        IProgramVariable pvar = getPatternVariable(n, type);

        ImmutableList<de.uka.ilkd.key.java.ast.declaration.Modifier> mods = map(n.getModifiers());
        return new LocalVariableDeclaration(mods, type, new VariableSpecification(pvar));
    }

    @Override
    public Object visit(RecordDeclaration n, Void arg) {
        return reportUnsupportedElement(n);
    }

    @Override
    public Object visit(CompactConstructorDeclaration n, Void arg) {
        return reportUnsupportedElement(n);
    }
    // endregion

    @Override
    public SchemaVariable visit(KeyMethodSignatureSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyProgramVariableSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyStatementSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyTypeSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyCcatchSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyExecutionContextSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyExecCtxtSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    @Override
    public SchemaVariable visit(KeyJumpLabelSV n, Void arg) {
        return lookupSchemaVariable(n.getText(), n);
    }

    private SchemaVariable lookupSchemaVariable(Name name) {
        return lookupSchemaVariable(name.asString(), name);
    }

    private SchemaVariable lookupSchemaVariable(SimpleName name) {
        return lookupSchemaVariable(name.asString(), name);
    }

    @NonNull
    private SchemaVariable lookupSchemaVariable(String name, Node context) {
        SchemaVariable n = schemaVariableNamespace.lookup(new org.key_project.logic.Name(name));
        if (n != null) {
            return n;
        } else {
            return reportError(context, "Schema variable not declared: " + name);
        }
    }

    private record FullVariableDeclarator(
            VariableDeclarator decl, ClassOrInterfaceDeclaration container, boolean isFinal,
            boolean isStatic, boolean isModel, boolean isGhost) {
        @Override
        public boolean equals(Object o) {
            if (o == null || getClass() != o.getClass())
                return false;
            FullVariableDeclarator that = (FullVariableDeclarator) o;
            final boolean generatedEquals = isFinal == that.isFinal && isModel == that.isModel &&
                    isGhost == that.isGhost &&
                    isStatic == that.isStatic &&
                    Objects.equals(decl, that.decl) &&
                    Objects.equals(container, that.container);

            if (!generatedEquals) {
                return false;
            }
            return container != null ? Objects.equals(container.getFullyQualifiedName(),
                that.container.getFullyQualifiedName()) : generatedEquals;
        }

        @Override
        public int hashCode() {
            return Objects.hash(decl, container,
                container != null ? container.getFullyQualifiedName() : 17, isFinal, isStatic,
                isModel, isGhost);
        }
    }

}
