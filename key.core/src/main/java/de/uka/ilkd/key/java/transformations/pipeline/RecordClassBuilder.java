/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.lang.annotation.ElementType;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.EnumSet;
import java.util.List;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import com.github.javaparser.ast.nodeTypes.NodeWithSimpleName;
import com.github.javaparser.ast.stmt.ReturnStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import org.jspecify.annotations.Nullable;

import static com.github.javaparser.ast.Modifier.DefaultKeyword.*;
import static de.uka.ilkd.key.java.transformations.AstFactory.assign;
import static de.uka.ilkd.key.java.transformations.AstFactory.attributeThis;

/// This transformation is made to transform any found [RecordDeclaration] into a corresponding
/// [ClassOrInterfaceDeclaration].
///
/// @author weigl
/// @see [Java SE 25](https://docs.oracle.com/en/java/javase/25/language/records.html)
/// @since 2026-03-11
public class RecordClassBuilder extends JavaTransformerAbstract {
    private static final Set<UnaryExpr.Operator> INCREMENTS = EnumSet.of(
        UnaryExpr.Operator.PREFIX_INCREMENT, UnaryExpr.Operator.PREFIX_DECREMENT,
        UnaryExpr.Operator.POSTFIX_INCREMENT, UnaryExpr.Operator.POSTFIX_DECREMENT);

    public RecordClassBuilder(TransformationPipelineServices pipelineServices) {
        super(pipelineServices);
    }

    @Override
    public void apply(CompilationUnit cu) {
        cu.walk(RecordDeclaration.class, it -> {
            ClassOrInterfaceDeclaration clazz = transform(it);
            it.replace(TransformationPipelineServices.withData(it, clazz));
        });
    }

    private ClassOrInterfaceDeclaration transform(RecordDeclaration recordDeclaration) {
        ClassOrInterfaceDeclaration clazz = new ClassOrInterfaceDeclaration();
        clazz.setModifiers(recordDeclaration.getModifiers());
        clazz.addModifier(FINAL);
        clazz.setName(recordDeclaration.getName());
        clazz.addExtendedType(java.lang.Record.class);
        addGenerated(clazz);

        for (Parameter parameter : recordDeclaration.getParameters()) {
            FieldDeclaration field = componentField(parameter);
            clazz.addMember(field);
            addGenerated(field);

            // only create a getter public final <type> <name>() { return <name>;}
            // unless there is no declaration in the record.
            if (recordDeclaration.getMethodsByName(parameter.getNameAsString()).isEmpty()) {
                MethodDeclaration getter = JavaTransformer.implicitlyDeclared(accessor(parameter));
                clazz.addMember(getter);
                addGenerated(getter);
                getter.setData(GENERATED_ACCESSOR, Boolean.TRUE);
                // only generated accessors are guaranteed not to throw; record patterns over a
                // record with an explicit accessor need MatchException handling and are rejected.
            }
        }

        createConstructor(recordDeclaration, clazz);

        var generated =
            createEquals(recordDeclaration, clazz) && createHashCode(recordDeclaration, clazz);

        if (generated && false) { // weigl: disabled, further discussion required.
            services.attachTypeSpec(clazz,
                equalFieldsEqualRecords(recordDeclaration));

            services.attachTypeSpec(clazz,
                "public static invariant_free (\\forall %s a; a.equals(a));"
                        .formatted(recordDeclaration.getNameAsString()));

            services.attachTypeSpec(clazz,
                "public static invariant_free (\\forall %s a,b; a.equals(b); b.equals(a));"
                        .formatted(recordDeclaration.getNameAsString()));

            services.attachTypeSpec(clazz,
                "public static invariant_free (\\forall %s a,b,c; a.equals(b) && b.equals(c); a.equals(c));"
                        .formatted(recordDeclaration.getNameAsString()));

            services.attachTypeSpec(clazz,
                "public static invariant_free (\\forall %s a,b; a.equals(b); a.hashCode() == b.hashCode());"
                        .formatted(recordDeclaration.getNameAsString()));
        }

        createToString(recordDeclaration, clazz);

        clazz.getMembers().addAll(recordDeclaration.getMembers());
        return clazz;
    }

    private void createConstructor(RecordDeclaration recordDeclaration,
            ClassOrInterfaceDeclaration clazz) {
        // Every other constructor of a record starts with an alternate constructor invocation, and
        // the canonical constructor contains none (JLS 8.10.4, 8.10.4.1).
        var optConstructor = recordDeclaration.getConstructors().stream()
                .filter(it -> !hasExplicitConstructorInvocation(it))
                .findFirst();
        var compactConstructors = recordDeclaration.getCompactConstructors();
        var componentNames = recordDeclaration.getParameters().stream()
                .map(NodeWithSimpleName::getNameAsString)
                .toList();
        // Checked before the bodies of the compact constructors are moved below.
        boolean assignsParameter = compactConstructors.stream()
                .anyMatch(it -> assignsAny(it, componentNames));

        // JML comments written directly before the canonical or compact constructor.
        List<BodyDeclaration<?>> userSpecs = new ArrayList<>();
        ConstructorDeclaration fullConstructor;
        if (optConstructor.isPresent()) {
            fullConstructor = optConstructor.get();
            userSpecs.addAll(takePrecedingJmlDocs(recordDeclaration, fullConstructor));
            // The explicit constructor is re-added below. Removing it here prevents it from
            // being added a second time together with the remaining record members.
            fullConstructor.remove();
        } else {
            fullConstructor = canonicalConstructor(recordDeclaration);
            if (compactConstructors.isEmpty()) {
                JavaTransformer.implicitlyDeclared(fullConstructor);
                addGenerated(fullConstructor);
            } else {
                // JLS 8.10.4.2: a compact constructor declares the canonical constructor with its
                // own modifiers and annotations; the canonical constructor takes its place, so
                // the JML before the compact constructor stays its specification
                var compact = compactConstructors.getFirst();
                fullConstructor.setModifiers(compact.getModifiers());
                fullConstructor.setAnnotations(compact.getAnnotations());
                TransformationPipelineServices.withData(compact, fullConstructor);
            }
        }

        for (var compactConstructor : compactConstructors) {
            userSpecs.addAll(takePrecedingJmlDocs(recordDeclaration, compactConstructor));
            fullConstructor.getBody().get().getStatements().add(0, compactConstructor.getBody());
            compactConstructor.remove();
        }

        // A user specification has to stay directly in front of the constructor, otherwise the
        // JML transformer attaches it to a different member or drops it entirely.
        clazz.getMembers().addAll(userSpecs);
        clazz.addMember(fullConstructor);

        // Synthesize a contract only when the fields are assigned by generated code from unchanged
        // parameters. A compact constructor assigns the final values of its parameters to the
        // fields (JLS 8.10.4.2), while a parameter in a postcondition denotes its value in the
        // pre-state. A compact constructor may also throw, so its contract is behavior instead of
        // normal_behavior. An explicit constructor and a user specification are left alone.
        if (optConstructor.isEmpty() && userSpecs.isEmpty() && !assignsParameter) {
            var fieldParamEqual = conjunction(componentNames.stream()
                    .map(it -> "%s == this.%s".formatted(it, it)));
            var behavior = compactConstructors.isEmpty() ? "normal_behavior" : "behavior";
            services.attachSpec(fullConstructor, """
                    public %s
                    requires true;
                    ensures %s;
                    assignable this.*;
                    """.formatted(behavior, fieldParamEqual));
        }
    }

    /**
     * Creates the field that a record declares implicitly for a record component (JLS 8.10.3):
     * private and final, with the name and the declared type of the component, the modifiers of
     * the component, and the annotations of the component that apply to fields or types.
     *
     * @param component the record component; its modifiers move to the field
     * @return the field, not yet a member of a type
     */
    static FieldDeclaration componentField(Parameter component) {
        FieldDeclaration field = new FieldDeclaration(Modifier.createModifierList(PRIVATE, FINAL),
            new VariableDeclarator(declaredType(component), component.getNameAsString()));
        field.getModifiers().addAll(component.getModifiers());
        field.setAnnotations(propagatedAnnotations(component, ElementType.FIELD));
        return field;
    }

    /**
     * Creates the accessor method that a record declares implicitly for a record component (JLS
     * 8.10.3): public, with the name and the declared type of the component, the annotations of
     * the component that apply to methods or types, and a body that returns the component field.
     * It is also final, as every method of a record class (JLS 8.10, 8.4.3.3), and it has the JML
     * modifiers of the component. Since the accessor only reads the component field, it is
     * specified as JML pure.
     *
     * @param component the record component
     * @return the accessor method, not yet a member of a type
     */
    static MethodDeclaration accessor(Parameter component) {
        MethodDeclaration accessor = new MethodDeclaration(new NodeList<>(),
            declaredType(component), component.getNameAsString());
        accessor.addModifier(PUBLIC);
        accessor.getModifiers().add(JavaTransformer.addedByKey(new Modifier(FINAL)));
        accessor.addModifier(JML_PURE);
        accessor.setAnnotations(propagatedAnnotations(component, ElementType.METHOD));
        for (var modifier : component.getModifiers()) {
            if (modifier.getKeyword() instanceof JmlDocModifier) {
                accessor.getModifiers().add(modifier.clone());
            }
        }
        accessor.getBody().get().addStatement(new ReturnStmt(component.getNameAsExpression()));
        return accessor;
    }

    /**
     * Creates the canonical constructor that a record declares implicitly (JLS 8.10.4): with the
     * access modifier of the record, a parameter for each record component, and a body that
     * assigns each parameter to its component field. A parameter has the annotations of its
     * component that apply to parameters or types.
     *
     * @param record the record declaration
     * @return the canonical constructor, not yet a member of a type
     */
    static ConstructorDeclaration canonicalConstructor(RecordDeclaration record) {
        ConstructorDeclaration constructor = new ConstructorDeclaration();
        constructor.setName(record.getNameAsString());
        constructor.setModifiers(TransformationPipelineServices.accessModifiers(record));
        var body = constructor.getBody().get();
        for (var component : record.getParameters()) {
            final var parameter = component.clone();
            parameter.setAnnotations(propagatedAnnotations(component, ElementType.PARAMETER));
            constructor.addParameter(parameter);
            body.addStatement(assign(attributeThis(parameter.getNameAsString()),
                parameter.getNameAsExpression()));
        }
        return constructor;
    }

    /**
     * Returns the declared type of a record component: for a variable arity record component the
     * array type of its type, otherwise its type (JLS 8.10.1).
     */
    private static Type declaredType(Parameter component) {
        Type type = component.getType().clone();
        if (!component.isVarArgs()) {
            return type;
        }
        NodeList<AnnotationExpr> annotations = new NodeList<>();
        component.getVarArgsAnnotations().forEach(it -> annotations.add(it.clone()));
        return new ArrayType(type, ArrayType.Origin.TYPE, annotations);
    }

    /**
     * Returns copies of the annotations of a record component that apply to a member that the
     * component implies: those whose annotation interface is applicable in the declaration context
     * of the member or in type contexts (JLS 8.10.3, 8.10.4).
     *
     * @param component the record component
     * @param context the declaration context of the member: a field, a method or a parameter
     */
    private static NodeList<AnnotationExpr> propagatedAnnotations(Parameter component,
            ElementType context) {
        NodeList<AnnotationExpr> result = new NodeList<>();
        for (AnnotationExpr annotation : component.getAnnotations()) {
            Set<ElementType> contexts =
                TransformationPipelineServices.applicableContexts(annotation);
            if (contexts.contains(context) || contexts.contains(ElementType.TYPE_USE)) {
                result.add(annotation.clone());
            }
        }
        return result;
    }

    /**
     * Returns whether the compact constructor contains an assignment, increment or decrement of a
     * simple name from the given list. The name can be parenthesized (JLS 15.8.5).
     */
    private static boolean assignsAny(CompactConstructorDeclaration constructor,
            List<String> names) {
        Predicate<Expression> isNamed = it -> {
            while (it instanceof EnclosedExpr enclosed) {
                it = enclosed.getInner();
            }
            return it instanceof NameExpr name && names.contains(name.getNameAsString());
        };
        return constructor.findFirst(AssignExpr.class, it -> isNamed.test(it.getTarget()))
                .isPresent()
                || constructor.findFirst(UnaryExpr.class,
                    it -> INCREMENTS.contains(it.getOperator()) && isNamed.test(it.getExpression()))
                        .isPresent();
    }

    /**
     * Returns whether a statement of the constructor body is an explicit constructor invocation.
     */
    private static boolean hasExplicitConstructorInvocation(ConstructorDeclaration constructor) {
        return constructor.getBody()
                .map(body -> body.getStatements().stream()
                        .anyMatch(Statement::isExplicitConstructorInvocationStmt))
                .orElse(false);
    }

    /** Returns the JML conjunction of the formulas, or {@code true} if there are none. */
    private static String conjunction(Stream<String> formulas) {
        String result = formulas.collect(Collectors.joining(" && "));
        return result.isEmpty() ? "true" : result;
    }

    /**
     * Removes and returns the JML documentation comments that directly precede the given member.
     *
     * @param recordDeclaration the record whose members are searched
     * @param member the member whose preceding JML documentation comments are removed
     * @return the removed JML documentation comments in their original order
     */
    private static List<BodyDeclaration<?>> takePrecedingJmlDocs(
            RecordDeclaration recordDeclaration, BodyDeclaration<?> member) {
        var members = recordDeclaration.getMembers();
        int index = -1;
        for (int i = 0; i < members.size(); i++) {
            if (members.get(i) == member) {
                index = i;
                break;
            }
        }
        var specs = new ArrayList<BodyDeclaration<?>>();
        while (index > 0 && members.get(index - 1) instanceof JmlDocDeclaration) {
            specs.add(0, members.remove(index - 1));
            index--;
        }
        return specs;
    }

    private void createToString(RecordDeclaration recordDeclaration,
            ClassOrInterfaceDeclaration clazz) {
        boolean hasNoToString = recordDeclaration.getMethodsBySignature("toString").isEmpty();
        if (hasNoToString) {
            MethodDeclaration toString = clazz.addMethod("toString", PUBLIC, FINAL, JML_NON_NULL);
            JavaTransformer.addedByKey(toString.addAndGetAnnotation(Override.class));
            toString.setType(String.class);
            ConcatBuilder concatBuilder = new ConcatBuilder();
            concatBuilder.addStr(clazz.getNameAsString() + "[");
            NodeList<Parameter> parameters = recordDeclaration.getParameters();
            for (int i = 0; i < parameters.size(); i++) {
                Parameter parameter = parameters.get(i);
                concatBuilder.addStr(parameter.getNameAsString() + "=");
                concatBuilder.addVar(parameter.getNameAsString());
                if (i < parameters.size() - 1) {
                    concatBuilder.addStr(",");
                }
            }
            concatBuilder.addStr("]");
            toString.getBody().get().addStatement(new ReturnStmt(concatBuilder.expr));
            addGenerated(JavaTransformer.implicitlyDeclared(toString));
        }
    }

    private boolean createHashCode(RecordDeclaration recordDeclaration,
            ClassOrInterfaceDeclaration clazz) {
        boolean hasNoHashcode = recordDeclaration.getMethodsBySignature("hashCode").isEmpty();
        if (hasNoHashcode) {
            MethodDeclaration hashCode = clazz.addMethod("hashCode", PUBLIC, FINAL);
            JavaTransformer.addedByKey(hashCode.addAndGetAnnotation(Override.class));
            hashCode.setType(Integer.TYPE);
            List<Expression> args = recordDeclaration.getParameters()
                    .stream().map(NodeWithSimpleName::getNameAsExpression)
                    .map(it -> (Expression) it)
                    .toList();
            hashCode.setBody(null);
            addGenerated(JavaTransformer.implicitlyDeclared(hashCode));

            services.attachSpec(hashCode, """
                    public normal_behavior
                    ensures true; requires true;
                    assignable \\strictly_nothing;
                    """);
        }
        return hasNoHashcode;
    }

    private boolean createEquals(RecordDeclaration recordDeclaration,
            ClassOrInterfaceDeclaration clazz) {
        boolean hasNoEquals =
            recordDeclaration.getMethodsBySignature("equals", "java.lang.Object").isEmpty()
                    && recordDeclaration.getMethodsBySignature("equals", "Object").isEmpty();
        if (hasNoEquals) {
            MethodDeclaration equals = clazz.addMethod("equals", PUBLIC, FINAL);
            JavaTransformer.addedByKey(equals.addAndGetAnnotation(Override.class));
            equals.setType(Boolean.TYPE);
            Type tObject = StaticJavaParser.parseType("java.lang.Object");
            var mods = new NodeList<Modifier>(/* new Modifier(JML_NULLABLE) */);
            equals.getParameters().add(new Parameter(mods, tObject, new SimpleName("o")));
            equals.setBody(null);


            services.attachSpec(equals, """
                    public normal_behavior
                    requires true;
                    ensures (
                                   (this == o) //equality of identity
                                || (o instanceof %s && o != null && %s)
                                || (o instanceof %s && o != null && %s)
                            ) <==> \\result;
                    ensures hashCode() != o.hashCode() ==> !\\result;
                    ensures o == null ==> !\\result;
                    assignable \\strictly_nothing;
                    """.formatted(
                recordDeclaration.getNameAsString(),
                conjunction(recordDeclaration.getParameters().stream()
                        .map(NodeWithSimpleName::getNameAsString)
                        .map(it -> "this.%s==((%s)o).%s".formatted(it,
                            recordDeclaration.getNameAsString(), it))),
                recordDeclaration.getNameAsString(),
                conjunction(recordDeclaration.getParameters().stream()
                        .map(it -> {
                            String pname = it.getNameAsString();
                            Type type = declaredType(it);
                            // An array type inherits equals from Object (JLS 10.7).
                            if (type instanceof PrimitiveType || type instanceof ArrayType)
                                return "(%s == ((%s)o).%s)".formatted(pname,
                                    recordDeclaration.getNameAsString(), pname);
                            else
                                return "( this.%s != null ? (this.%s.equals(((%s)o).%s)) : (((%s)o).%s == null))"
                                        .formatted(pname, pname,
                                            recordDeclaration.getNameAsString(), pname,
                                            recordDeclaration.getNameAsString(), pname);
                        }))));

            /*
             * Nobody only contract:
             * BlockStmt body = equals.getBody().get();
             * body.addStatement(
             * mark(services.parseStatement("if(this == o) return true;")));
             * body.addStatement(
             * mark(services.parseStatement("if(!(o instanceof %s)) return false;".formatted(clazz.
             * getNameAsString()))));
             *
             * body.addStatement(
             * mark(services.parseStatement("final %s that = (%s) o;"
             * .formatted(clazz.getNameAsString(), clazz.getNameAsString()))));
             *
             * Expression equalFields = recordDeclaration.getParameters().stream()
             * .map(it -> callObjects("equals", it.getNameAsExpression(),
             * new FieldAccessExpr(new NameExpr("that"), it.getNameAsString())))
             * .reduce((a, b) -> new BinaryExpr(a, b, BinaryExpr.Operator.AND))
             * .orElse(new BooleanLiteralExpr(true));
             * body.addStatement(mark(new ReturnStmt(equalFields)));
             *
             * body.addStatement(mark(new ReturnStmt(new BooleanLiteralExpr(true))));
             */
            addGenerated(JavaTransformer.implicitlyDeclared(equals));
        }
        return hasNoEquals;
    }

    private static @Nullable String equalFieldsEqualRecords(RecordDeclaration recordDeclaration) {
        if (recordDeclaration.getParameters().isEmpty()) {
            return null;
        }

        var identityOfFields = recordDeclaration.getParameters().stream()
                .map(Parameter::getNameAsString)
                .map(it -> "a.%s == b.%s".formatted(it, it))
                .collect(Collectors.joining(" && "));

        return "public invariant_free (\\forall %s a,b; %s; a.equals(b));".formatted(
            recordDeclaration.getNameAsString(),
            identityOfFields);
    }

    private Expression callObjects(String method, Expression... exprs) {
        return callObjects(method, Arrays.stream(exprs).toList());
    }

    private Expression callObjects(String method, List<Expression> exprs) {
        var objects =
            new FieldAccessExpr(new FieldAccessExpr(new NameExpr("java"), "lang"), "Objects");
        return new MethodCallExpr(objects, method, new NodeList<>(exprs));
    }

    private static final class ConcatBuilder {
        public Expression expr = null;


        public ConcatBuilder addStr(String s) {
            return concat(new StringLiteralExpr(s));
        }

        private ConcatBuilder concat(com.github.javaparser.ast.expr.Expression expr) {
            if (this.expr == null) {
                this.expr = expr;
            } else {
                this.expr = new BinaryExpr(this.expr, expr, BinaryExpr.Operator.PLUS);
            }
            return this;
        }

        public ConcatBuilder addVar(String s) {
            return concat(new NameExpr(s));
        }
    }
}
