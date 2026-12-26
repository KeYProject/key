/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.lang.annotation.ElementType;
import java.util.*;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.loader.JavaParserFactory;
import de.uka.ilkd.key.java.transformations.ConstantExpressionEvaluator;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLAssertStatement;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLLoopSpec;
import de.uka.ilkd.key.speclang.njml.PreParser;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.*;
import com.github.javaparser.ast.visitor.VoidVisitorAdapter;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.resolution.declarations.ResolvedAnnotationDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedFieldDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedValueDeclaration;
import com.github.javaparser.resolution.model.SymbolReference;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.resolution.types.ResolvedType;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.java.transformations.MarkerStatementHelper.KEY_ASSERT;


/**
 * @author Alexander Weigl
 * @version 1 (11/2/21)
 */
@NullMarked
public class TransformationPipelineServices {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(TransformationPipelineServices.class);

    private final TransformerCache cache;

    private final JavaParserFactory javaParserFactory;

    private List<PositionedString> warnings = new ArrayList<>(8);

    public TransformationPipelineServices(JavaParserFactory javaParserFactory,
            TransformerCache cache) {
        this.cache = cache;
        this.javaParserFactory = javaParserFactory;
    }

    static void addSpec(Node nextMember, TextualJMLConstruct specCase) {
        if (!nextMember.containsData(JMLTransformer.KEY_SPEC_CASE)) {
            nextMember.setData(JMLTransformer.KEY_SPEC_CASE, new ArrayList<>(4));
        }
        List<TextualJMLConstruct> specList = nextMember.getData(JMLTransformer.KEY_SPEC_CASE);
        specList.add(specCase);
    }

    static @NonNull PreParser getPreParser() {
        return new PreParser();
    }

    static void addClassSpec(TypeDeclaration<?> td, TextualJMLConstruct c) {
        if (!td.containsData(JMLTransformer.KEY_CLASS_SPEC)) {
            td.setData(JMLTransformer.KEY_CLASS_SPEC, new ArrayList<>(4));
        }
        List<TextualJMLConstruct> specList = td.getData(JMLTransformer.KEY_CLASS_SPEC);
        specList.add(c);
    }

    static void addLoopSpec(Node nextMember, TextualJMLLoopSpec spec) {
        if (!nextMember.containsData(JMLTransformer.KEY_LOOP_SPEC)) {
            nextMember.setData(JMLTransformer.KEY_LOOP_SPEC, new ArrayList<>(4));
        }
        List<TextualJMLLoopSpec> specList = nextMember.getData(JMLTransformer.KEY_LOOP_SPEC);
        specList.add(spec);
    }


    public static List<TextualJMLLoopSpec> getLoopSpec(Node n) {
        if (!n.containsData(JMLTransformer.KEY_LOOP_SPEC)) {
            return Collections.emptyList();
        }
        return n.getData(JMLTransformer.KEY_LOOP_SPEC);
    }

    public static List<TextualJMLConstruct> getClassSpec(Node td) {
        if (!td.containsData(JMLTransformer.KEY_CLASS_SPEC)) {
            return Collections.emptyList();

        }
        return td.getData(JMLTransformer.KEY_CLASS_SPEC);
    }

    public static List<TextualJMLConstruct> getSpec(Node n) {
        if (!n.containsData(JMLTransformer.KEY_SPEC_CASE)) {
            return Collections.emptyList();
        }
        return n.getData(JMLTransformer.KEY_SPEC_CASE);
    }

    public void addWarning(PositionedString warning) {
        warnings.add(warning);
    }

    public void addWarnings(ImmutableList<PositionedString> w) {
        warnings.addAll(w.toList());
    }

    public void addWarnings(List<PositionedString> warnings) {
        this.warnings.addAll(warnings);
    }


    public TransformerCache getCache() {
        return cache;
    }

    public ConstantExpressionEvaluator getConstantEvaluator() {
        return new ConstantExpressionEvaluator();
    }

    public String getId(TypeDeclaration<?> td) {
        return td.getNameAsString();
    }

    /**
     * returns the default value of the given type
     * according to JLS Sect. 4.5.5
     *
     * @return the default value of the given type
     *         according to JLS Sect. 4.5.5
     */
    public @Nullable Expression getDefaultValue(Type type) {
        if (type instanceof ReferenceType) {
            return new NullLiteralExpr();
        } else if (type instanceof PrimitiveType ptype) {
            switch (ptype.getType()) {
                case BOOLEAN:
                    return new BooleanLiteralExpr(false);
                case BYTE:
                case SHORT:
                case INT:
                    return new IntegerLiteralExpr("0");
                case LONG:
                    return new LongLiteralExpr("0");

                case CHAR:
                    return new CharLiteralExpr((char) 0);
                case FLOAT:
                    return new DoubleLiteralExpr("0.0f");
                case DOUBLE:
                    return new DoubleLiteralExpr("0.0");
            }
        }
        LOGGER.error("makeImplicitMembersExplicit: unknown primitive type: {}", type);
        return null;
    }

    public @Nullable ClassOrInterfaceType getType(String... names) {
        ClassOrInterfaceType type = null;
        for (String name : names) {
            type = new ClassOrInterfaceType(type, name);
        }
        return type;
    }

    public @Nullable Name getName(String... names) {
        Name type = null;
        for (String name : names) {
            type = new Name(type, name);
        }
        return type;
    }

    /**
     * Returns whether a variable of a field declaration is static, final and a constant variable
     * (JLS 4.12.4). Such a field is not prepared or initialized by the class initialization. This
     * differs from the JLS, but the behavior is the same for completely compiled programs.
     *
     * @param field the field declaration
     * @param variable a variable of {@code field}
     * @return true if {@code variable} is a static constant variable
     */
    public boolean isConstantField(FieldDeclaration field, VariableDeclarator variable) {
        return field.isStatic() && field.isFinal()
                && getConstantEvaluator().valueOf(variable).isPresent();
    }

    public ClassOrInterfaceType getType(TypeDeclaration<?> decl) {
        return new ClassOrInterfaceType(null, decl.getName(), null);
    }

    /**
     * The component type of a resolved array type always materializes here: it is either an array
     * itself, a reference type, or a primitive type, each handled by a branch above, so this
     * method cannot return {@code null} for it. The {@code @Nullable} return type only reflects
     * the fall-through for non-Java types.
     */
    @SuppressWarnings("argument.type.incompatible")
    public @Nullable Type getType(ResolvedType type) {
        if (type.isArray()) {
            // TODO weigl type.arrayLevel()
            return new ArrayType(getType(type.asArrayType().getComponentType()));
        }

        if (type.isReferenceType()) {
            return getType(type.asReferenceType().getQualifiedName().split("[.]"));
        }

        if (type.isPrimitive()) {
            return new PrimitiveType(PrimitiveType.Primitive.valueOf(type.asPrimitive().name()));
        }

        return null;
    }

    public List<SymbolReference<? extends ResolvedValueDeclaration>> getUsages(
            ResolvedValueDeclaration v, Node node) {
        // TODO
        return Collections.emptyList();
    }

    /**
     * KEY for a statement of a normal form {@code $init} that executes an instance initializer or
     * the initializer of an instance variable: the member that it executes (JLS 12.5).
     */
    public static final DataKey<BodyDeclaration<?>> KEY_INITIALIZER_OF = new DataKey<>() {
    };

    /**
     * KEY for the body of a normal form {@code $init} that executes the instance initializers and
     * the initializers of the instance variables: the index of the first of these statements.
     */
    public static final DataKey<Integer> KEY_INITIALIZERS_AT = new DataKey<>() {
    };

    /**
     * KEY for a static ghost field: the statement that executes its initializer, which is a JML
     * expression. The class initialization executes the statement at the place of the field (JLS
     * 12.4.2).
     */
    public static final DataKey<Statement> KEY_GHOST_INITIALIZER = new DataKey<>() {
    };

    /**
     * Returns the statement of a normal form {@code $init} that assigns the initializer of an
     * instance variable to it, marked with {@link #KEY_INITIALIZER_OF}.
     *
     * @param field the field declaration
     * @param variable the variable of the field declaration, with an initializer
     * @return the statement
     */
    private static Statement fieldInitializer(FieldDeclaration field,
            VariableDeclarator variable) {
        final var access =
            new FieldAccessExpr(new ThisExpr(), new NodeList<>(), variable.getName().clone());
        final Statement statement = new ExpressionStmt(new AssignExpr(access,
            variable.getInitializer().orElseThrow().clone(), AssignExpr.Operator.ASSIGN));
        statement.setData(KEY_INITIALIZER_OF, field);
        return statement;
    }

    /**
     * Adds a method {@code $objectInitializer<i>} that executes a member of a class when an object
     * is created: an instance initializer or the initializer of an instance ghost field. The
     * method has no parameters. A name in its body therefore never denotes a parameter of the
     * constructor that calls the method (JLS 6.3).
     *
     * @param type the class
     * @param member the member that the method executes
     * @param body the body of the method
     * @return the call of the method in a normal form {@code $init}, marked with
     *         {@link #KEY_INITIALIZER_OF}
     */
    public static Statement objectInitializer(TypeDeclaration<?> type, BodyDeclaration<?> member,
            BlockStmt body) {
        final long number = type.getMethods().stream().filter(it -> it.getNameAsString()
                .startsWith(PipelineConstants.OBJECT_INITIALIZER_IDENTIFIER)).count();
        return objectInitializer(type, member, body, (int) number);
    }

    private static Statement objectInitializer(TypeDeclaration<?> type, BodyDeclaration<?> member,
            BlockStmt body, int number) {
        final String name = PipelineConstants.OBJECT_INITIALIZER_IDENTIFIER + number;
        final var method = type.addMethod(name, Modifier.DefaultKeyword.PRIVATE);
        method.setBody(body);
        method.setParentNode(type);
        final Statement call = new ExpressionStmt(new MethodCallExpr(name));
        call.setData(KEY_INITIALIZER_OF, member);
        return call;
    }

    /// The list of statements is the smallest list that contains a copy
    /// assignment for each instance field initializer of class cd,
    /// e.g. ` i = 0; ` for ` public int i = 0; ` or
    /// a reference to the private method
    /// `<objectInitializer>_i_ refering to the i-th object
    /// initializer of cd. These private declared methods are created on
    /// the fly. Example for
    /// ```
    /// class C {
    /// int i = 0;
    /// {
    /// int j = 3;
    /// i = j + 5;
    /// }
    /// public C () {} ...
    /// }
    /// ```
    /// the following list of size two is returned
    /// ```
    /// [ i = 0;, &lt;objectInitializer&gt;0(); ]
    /// ```
    /// where `
    /// ```
    /// private &lt;objectInitializer&gt;0() {
    /// int j = 3;
    /// i = j + 5;
    /// }
    /// ```
    ///
    /// @param cd the TypeDeclaration of which the initializers have to be collected
    /// @return the list of copy assignments and method references realizing the initializers.`
    public NodeList<Statement> getInitializers(ClassOrInterfaceDeclaration cd) {
        NodeList<Statement> result = new NodeList<>();
        int objectInitializerCount = 0;
        for (BodyDeclaration<?> member : cd.getMembers().toArray(new BodyDeclaration<?>[0])) {
            if (member instanceof InitializerDeclaration init &&
                    !init.isStatic()) {
                result.add(objectInitializer(cd, init, init.getBody().clone(),
                    objectInitializerCount));
                objectInitializerCount += 1;
            } else if (member instanceof FieldDeclaration field &&
                    !field.isStatic()) {
                for (VariableDeclarator variable : field.getVariables()) {
                    if (variable.getInitializer().isPresent()) {
                        result.add(fieldInitializer(field, variable));
                    }
                }
            }
        }

        return result;
    }

    /**
     * Returns copies of the access modifiers of a declaration: {@code public}, {@code protected}
     * or {@code private}. The list is empty for a declaration with package access (JLS 6.6.1).
     *
     * @param declaration a declaration
     * @return the access modifiers
     */
    public static NodeList<Modifier> accessModifiers(NodeWithModifiers<?> declaration) {
        final NodeList<Modifier> result = new NodeList<>();
        for (Modifier modifier : declaration.getModifiers()) {
            if (modifier.getKeyword() == Modifier.DefaultKeyword.PUBLIC
                    || modifier.getKeyword() == Modifier.DefaultKeyword.PROTECTED
                    || modifier.getKeyword() == Modifier.DefaultKeyword.PRIVATE) {
                result.add(modifier.clone());
            }
        }
        return result;
    }

    /**
     * Returns the contexts in which the annotation interface of an annotation is applicable: the
     * element values of the {@code @Target} annotation of its declaration. An annotation interface
     * without {@code @Target} annotation is applicable in all declaration contexts and in no type
     * context (JLS 9.6.4.1). An annotation interface whose declaration cannot be resolved or has
     * no source counts as one without {@code @Target} annotation.
     */
    public static Set<ElementType> applicableContexts(AnnotationExpr annotation) {
        Optional<AnnotationExpr> target = annotationInterface(annotation)
                .flatMap(it -> it.toAst(AnnotationDeclaration.class))
                .flatMap(it -> it.getAnnotations().stream()
                        .filter(TransformationPipelineServices::isTarget).findFirst());
        if (target.isEmpty()) {
            return EnumSet.complementOf(EnumSet.of(ElementType.TYPE_USE));
        }
        Expression value = target.get() instanceof SingleMemberAnnotationExpr single
                ? single.getMemberValue()
                : target.get() instanceof NormalAnnotationExpr normal
                        ? normal.getPairs().stream()
                                .filter(it -> it.getNameAsString().equals("value"))
                                .map(MemberValuePair::getValue).findFirst().orElse(null)
                        : null;
        List<Expression> values = value instanceof ArrayInitializerExpr array ? array.getValues()
                : value == null ? List.of() : List.of(value);
        Set<ElementType> result = EnumSet.noneOf(ElementType.class);
        for (Expression element : values) {
            // ElementType.FIELD, java.lang.annotation.ElementType.FIELD or a statically imported
            // FIELD
            String name = element instanceof FieldAccessExpr access ? access.getNameAsString()
                    : element instanceof NameExpr simple ? simple.getNameAsString() : "";
            Arrays.stream(ElementType.values()).filter(it -> it.name().equals(name))
                    .forEach(result::add);
        }
        return result;
    }

    private static boolean isTarget(AnnotationExpr annotation) {
        return annotationInterface(annotation).map(ResolvedAnnotationDeclaration::getQualifiedName)
                .filter(java.lang.annotation.Target.class.getName()::equals).isPresent();
    }

    /** Returns the annotation interface of an annotation, or empty if it cannot be resolved. */
    private static Optional<ResolvedAnnotationDeclaration> annotationInterface(
            AnnotationExpr annotation) {
        try {
            return Optional.of(annotation.resolve());
        } catch (UnsolvedSymbolException | ClassCastException e) {
            // JavaParser casts the type that the name denotes, which may be no annotation interface
            return Optional.empty();
        }
    }

    /**
     * Returns a node that replaces another node, with the node data and the source position of the
     * replaced node: for example, the scope of the {@code .jml} file of a record or an enum, or the
     * parameter names of the specification of a compact constructor. JML comments apply to a
     * declaration with a source position.
     *
     * @param replaced the node that is replaced
     * @param replacement the node that replaces it
     * @return the replacement
     */
    // the wildcard DataKey in getDataKeys() cannot infer the type parameter of copyData
    @SuppressWarnings("type.arguments.not.inferred")
    public static <N extends Node> N withData(Node replaced, N replacement) {
        for (DataKey<?> key : replaced.getDataKeys()) {
            copyData(key, replaced, replacement);
        }
        replaced.getTokenRange().ifPresent(replacement::setTokenRange);
        return replacement;
    }

    private static <T> void copyData(DataKey<T> key, Node from, Node to) {
        to.setData(key, from.getData(key));
    }

    @SuppressWarnings("unchecked") // Node.clone() erases the element type; N is the caller-chosen
    // element type and cannot be verified statically
    public static @Nullable <N extends Node> NodeList<N> cloneList(@Nullable NodeList<N> list) {
        if (list == null) {
            return null;
        }
        var seq = list.stream()
                .map(Node::clone)
                .map(it -> (N) it)
                .collect(Collectors.toList());
        return new NodeList<>(seq);
    }

    public @Nullable Expression getDefaultValue(ResolvedType type) {
        if (type.isPrimitive()) {
            var p = type.asPrimitive();
            if (p.isBoolean()) {
                return new BooleanLiteralExpr(false);
            }

            final var name = p.name();
            return switch (name.toLowerCase()) {
                case "int", "byte", "short" -> new IntegerLiteralExpr("0");
                case "char" -> new CharLiteralExpr("0");
                case "float", "double" -> new DoubleLiteralExpr("0.0");
                default ->
                    throw new IllegalStateException("Unexpected value: " + name.toLowerCase());
            };
        }

        if (type.isReferenceType()
                || type.isNull()
                || type.isArray()) {
            return new NullLiteralExpr();
        }

        if (type.isVoid()) {
            throw new RuntimeException();
        }

        return null;
    }

    public JavaParser getParser() {
        return javaParserFactory.createJavaParser();
    }

    public Statement parseStatement(String code) {
        return getParser().parseStatement(code).getResult().orElseThrow();
    }

    public void attachTypeSpec(TypeDeclaration<?> clazz, @Nullable String spec) {
        if (spec == null)
            return;
        PreParser pp = getPreParser();
        ImmutableList<TextualJMLConstruct> specification = pp.parseClassLevel(spec);
        specification.forEach(it -> addClassSpec(clazz, it));
    }

    public void attachSpec(Node node, @Nullable String spec) {
        if (spec == null)
            return;
        PreParser pp = getPreParser();
        ImmutableList<TextualJMLConstruct> specification = pp.parseClassLevel(spec);
        specification.forEach(it -> addSpec(node, it));
        LOGGER.info("Generated specification {} for {}", spec, node);
    }

    public void attachAssertion(Node node, @Nullable String spec) {
        if (spec == null)
            return;
        PreParser pp = getPreParser();
        ImmutableList<TextualJMLConstruct> specification =
            pp.parseMethodLevel(spec, null, Position.UNDEFINED);
        TextualJMLAssertStatement expr = (TextualJMLAssertStatement) specification.get(0);
        node.setData(KEY_ASSERT, expr);
        LOGGER.info("Generated specification {} for {}", spec, node);
    }


    /**
     * Cache of important data. This is done mainly for performance reasons.
     * It contains the following info:
     * - list of comp. units
     * - their class declarations
     * - a mapping from local classes to their needed final variables.
     * <p>
     * Objects are created upon the first request.
     *
     * @author MU
     */
    public static class TransformerCache {
        private final NodeList<CompilationUnit> cUnits = new NodeList<>();
        private @Nullable Set<TypeDeclaration<?>> classDeclarations;

        public TransformerCache(List<CompilationUnit> cUnits) {
            this.cUnits.addAll(cUnits);
        }

        public Set<TypeDeclaration<?>> typeDeclarations() {
            if (classDeclarations == null) {
                init();
            }
            return Objects.requireNonNull(classDeclarations,
                "classDeclarations are initialized by init()");
        }

        private void init() {
            classDeclarations = new HashSet<>();
            class FindTypes extends VoidVisitorAdapter<Void> {
                @Override
                public void visit(EnumDeclaration n, Void arg) {
                    Objects.requireNonNull(classDeclarations,
                        "classDeclarations are initialized by init()").add(n);
                    super.visit(n, arg);
                }

                @Override
                public void visit(ClassOrInterfaceDeclaration n, Void arg) {
                    Objects.requireNonNull(classDeclarations,
                        "classDeclarations are initialized by init()").add(n);
                    super.visit(n, arg);
                }

                @Override
                public void visit(RecordDeclaration n, Void arg) {
                    Objects.requireNonNull(classDeclarations,
                        "classDeclarations are initialized by init()").add(n);
                    super.visit(n, arg);
                }

                @Override
                public void visit(AnnotationDeclaration n, Void arg) {
                    Objects.requireNonNull(classDeclarations,
                        "classDeclarations are initialized by init()").add(n);
                    super.visit(n, arg);
                }
            }
            cUnits.accept(new FindTypes(), null);
        }

        public Set<ClassOrInterfaceDeclaration> classDeclarations() {
            return typeDeclarations().stream()
                    .filter(BodyDeclaration::isClassOrInterfaceDeclaration)
                    .map(it -> (ClassOrInterfaceDeclaration) it)
                    .collect(Collectors.toSet());
        }

        public Set<EnumDeclaration> enumDeclarations() {
            return typeDeclarations().stream()
                    .filter(BodyDeclaration::isEnumDeclaration)
                    .map(it -> (EnumDeclaration) it)
                    .collect(Collectors.toSet());
        }


        public Set<RecordDeclaration> recordDeclarations() {
            return typeDeclarations().stream()
                    .filter(BodyDeclaration::isRecordDeclaration)
                    .map(it -> (RecordDeclaration) it)
                    .collect(Collectors.toSet());
        }

        public List<ResolvedReferenceType> getAllSupertypes(TypeDeclaration<?> td) {
            return td.resolve().getAncestors();
        }

        public List<CompilationUnit> getUnits() {
            return cUnits;
        }

    }

    /// Gets local variables outside the anonymous class `n` that should be treated as final fields
    /// for said anonymous class.
    public @Nullable List<ResolvedValueDeclaration> getLocalVarsExternalToAnonClass(
            TypeDeclaration<?> n) {
        return CaptureVariableCollector.collect(n).get(n);
    }

    public @Nullable List<ResolvedValueDeclaration> getLocalVarsExternalToAnonClass(LambdaExpr n) {
        return CaptureVariableCollector.collect(n).get(n);
    }

    private static final class CaptureVariableCollector {
        public static Map<Node, List<ResolvedValueDeclaration>> collect(Node root) {
            Map<Node, List<ResolvedValueDeclaration>> result = new HashMap<>();

            // Handle lambdas
            root.findAll(LambdaExpr.class).forEach(lambda -> {
                result.put(lambda, findCaptured(lambda));
            });

            // Handle anonymous classes
            root.findAll(ObjectCreationExpr.class).stream()
                    .filter(oce -> oce.getAnonymousClassBody().isPresent())
                    .forEach(anon -> {
                        result.put(anon, findCaptured(anon));
                    });

            return result;
        }

        private static List<ResolvedValueDeclaration> findCaptured(Node scopeNode) {
            Set<ResolvedValueDeclaration> captured = new HashSet<>();

            scopeNode.findAll(NameExpr.class).forEach(nameExpr -> {
                try {
                    ResolvedValueDeclaration resolved = nameExpr.resolve();

                    // Only local variables
                    if (resolved instanceof VariableDeclarator) {
                        resolved.toAst().ifPresent(declNode -> {
                            if (!isInside(scopeNode, declNode)) {
                                captured.add(resolved);
                            }
                        });
                    }

                } catch (Exception ignored) {
                }
            });

            return new ArrayList<>(captured);
        }

        private static boolean isInside(Node container, Node declaration) {
            return declaration.getRange().isPresent() &&
                    container.getRange().isPresent() &&
                    container.containsWithinRange(declaration);
        }
    }

    /**
     * Returns whether a field is static. A field of an interface is static without the modifier
     * (JLS 9.3), except for a JML instance field. {@link ResolvedFieldDeclaration#isStatic()}
     * considers only the modifier.
     *
     * @param field the field
     * @return true if {@code field} is static
     */
    public static boolean isStatic(ResolvedFieldDeclaration field) {
        return field.isStatic() || field.toAst(FieldDeclaration.class)
                .filter(f -> f.isStatic() && !f.hasModifier(Modifier.DefaultKeyword.JML_INSTANCE))
                .isPresent();
    }

    /**
     * Returns the type declarations from {@code start} to the innermost one that has a member
     * (JLS 6.4.1). The search starts at {@code start} and continues with the type declarations
     * that lexically enclose it. A name without qualifier denotes a member of the last element.
     *
     * @param start the type declaration that contains the name
     * @param access the access of the member
     * @param owner the class that declares the member
     * @return the path, innermost first. It is empty if no type declaration on this path has the
     *         member.
     */
    public static List<TypeDeclaration<?>> pathToTypeWithMember(TypeDeclaration<?> start,
            AccessSpecifier access, ResolvedReferenceTypeDeclaration owner) {
        final List<TypeDeclaration<?>> path = new ArrayList<>();
        Optional<TypeDeclaration<?>> current = Optional.of(start);
        while (current.isPresent()) {
            path.add(current.get());
            if (isMember(current.get().resolve(), access, owner)) {
                return path;
            }
            current = current.get().findAncestor(TypeDeclaration.class).map(t -> t);
        }
        return List.of();
    }

    /**
     * Returns whether a field or method declared in {@code owner} with the given access is a
     * member of {@code type} (JLS 8.2). A private member is not inherited. A member without access
     * modifier is inherited only if {@code type} and all classes between it and {@code owner} are
     * in the package of {@code owner}. A member of an interface is public.
     *
     * @param type a class
     * @param access the access of the member
     * @param owner the class that declares the member
     * @return true if the member is a member of {@code type}
     */
    public static boolean isMember(ResolvedReferenceTypeDeclaration type, AccessSpecifier access,
            ResolvedReferenceTypeDeclaration owner) {
        if (type.getQualifiedName().equals(owner.getQualifiedName())) {
            return true;
        }
        if (!type.canBeAssignedTo(owner)) {
            return false;
        }
        return switch (access) {
            case PRIVATE -> false;
            case NONE -> owner.isInterface() || owner.isAnnotation()
                    || type.getPackageName().equals(owner.getPackageName())
                            && type.getAncestors(true).stream()
                                    .flatMap(a -> a.getTypeDeclaration().stream())
                                    .anyMatch(a -> isMember(a, access, owner));
            default -> true;
        };
    }
}
