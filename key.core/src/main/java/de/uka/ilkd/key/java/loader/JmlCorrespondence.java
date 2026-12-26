/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.util.ArrayList;
import java.util.EnumSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.transformations.pipeline.JavaTransformer;

import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.ast.expr.ArrayInitializerExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.MemberValuePair;
import com.github.javaparser.ast.expr.NormalAnnotationExpr;
import com.github.javaparser.ast.expr.SingleMemberAnnotationExpr;
import com.github.javaparser.ast.nodeTypes.NodeWithImplements;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.nodeTypes.NodeWithParameters;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.ast.type.WildcardType;
import com.github.javaparser.resolution.declarations.ResolvedAnnotationDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedAnnotationMemberDeclaration;
import com.github.javaparser.resolution.types.ResolvedType;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Whether a declaration of a {@code .jml} file corresponds to a Java declaration (JML RM §17.2).
 * A corresponding declaration has the same name, types, non-JML modifiers and annotations as the
 * Java declaration; its JML and the names of its parameters may differ.
 * <p>
 * {@link #key(BodyDeclaration)} gives the Java declaration that a {@code .jml} declaration can
 * correspond to; {@link #describe(BodyDeclaration)} gives what has to be the same. A type is
 * compared after its resolution, in the file of its declaration (see {@link JmlScope}).
 */
@NullMarked
final class JmlCorrespondence {

    private JmlCorrespondence() {
    }

    /**
     * Returns which declarations a declaration can correspond to: its kind and name, for a
     * method or constructor also the types of its parameters (JLS 8.4.2).
     *
     * @return the key, or {@code null} for a declaration that corresponds to no Java declaration,
     *         such as an initializer
     */
    static @Nullable String key(BodyDeclaration<?> declaration) {
        return switch (declaration) {
            case MethodDeclaration method -> "method " + method.getNameAsString()
                + parameterTypes(method);
            case ConstructorDeclaration constructor -> "constructor "
                + constructor.getNameAsString() + parameterTypes(constructor);
            // JLS 8.10.4.2: a compact constructor declares the canonical constructor, with a
            // parameter for each record component
            case CompactConstructorDeclaration constructor -> "constructor "
                + constructor.getNameAsString() + parameterTypes(record(constructor));
            case FieldDeclaration field -> "field " + field.getVariable(0).getNameAsString();
            case TypeDeclaration<?> type -> "type " + type.getNameAsString();
            case EnumConstantDeclaration constant -> "enum constant " + constant.getNameAsString();
            case AnnotationMemberDeclaration element -> "annotation interface element "
                + element.getNameAsString();
            default -> null;
        };
    }

    /**
     * Returns the name, types, non-JML modifiers and annotations of a declaration (JML RM
     * §17.2), written as a Java declaration without body, initializer, JML and parameter names,
     * such as {@code public final int m(int, java.lang.String) throws java.io.IOException}. A
     * {@code .jml} declaration corresponds to the Java declaration with its key if the two
     * descriptions are equal. The modifiers are those written; the exception types,
     * superinterfaces and permitted direct subclasses are sorted.
     */
    static String describe(BodyDeclaration<?> declaration) {
        return describe(declaration,
            declaration instanceof FieldDeclaration field ? field.getVariable(0) : null);
    }

    /**
     * Returns the description of one variable of a field declaration, as by
     * {@link #describe(BodyDeclaration)}: a field declaration of several variables declares one
     * field per variable (JLS 8.3).
     */
    static String describe(FieldDeclaration field, VariableDeclarator variable) {
        return describe((BodyDeclaration<?>) field, variable);
    }

    /**
     * Returns the description of a declaration. A modifier or an annotation that KeY adds to a
     * member that the JLS declares implicitly ({@link JavaTransformer#ADDED_BY_KEY}) is not part of
     * the description: a {@code .jml} declaration corresponds to the declaration of the JLS.
     */
    private static String describe(BodyDeclaration<?> declaration,
            @Nullable VariableDeclarator variable) {
        List<AnnotationExpr> written = declaration.getAnnotations().stream()
                .filter(it -> !it.containsData(JavaTransformer.ADDED_BY_KEY))
                .toList();
        List<String> parts = new ArrayList<>(annotations(written));
        for (Modifier.DefaultKeyword modifier : modifiers(declaration)) {
            parts.add(modifier.asString());
        }
        switch (declaration) {
            case TypeDeclaration<?> type -> {
                parts.add(type instanceof EnumDeclaration ? "enum"
                        : type instanceof RecordDeclaration ? "record"
                                : type instanceof AnnotationDeclaration ? "@interface"
                                        : isInterface(type) ? "interface" : "class");
                parts.add(type.getNameAsString() + (type instanceof RecordDeclaration record
                        ? components(record.getParameters())
                        : ""));
                if (type instanceof ClassOrInterfaceDeclaration declared
                        && !declared.isInterface()) {
                    // JLS 8.1.4: a class without extends clause extends Object
                    parts.add("extends " + (declared.getExtendedTypes().isEmpty()
                            ? Object.class.getName()
                            : type(declared.getExtendedTypes(0))));
                }
                List<ClassOrInterfaceType> superinterfaces =
                    type instanceof ClassOrInterfaceDeclaration declared && declared.isInterface()
                            ? declared.getExtendedTypes()
                            : type instanceof NodeWithImplements<?> implementing
                                    ? implementing.getImplementedTypes()
                                    : List.of();
                if (!superinterfaces.isEmpty()) {
                    parts.add((isInterface(type) ? "extends " : "implements ")
                            + sortedTypes(superinterfaces));
                }
                if (type instanceof ClassOrInterfaceDeclaration declared
                        && !declared.getPermittedTypes().isEmpty()) {
                    // compared as written: without a permits clause, the permitted direct
                    // subclasses are those of the compilation unit (JLS 8.1.6, 9.1.4)
                    parts.add("permits " + sortedTypes(declared.getPermittedTypes()));
                }
            }
            case FieldDeclaration field -> {
                VariableDeclarator declared = variable != null ? variable : field.getVariable(0);
                parts.add(type(declared.getType()));
                parts.add(declared.getNameAsString());
            }
            case CallableDeclaration<?> callable -> {
                if (callable instanceof MethodDeclaration method) {
                    parts.add(type(method.getType()));
                }
                parts.add(callable.getNameAsString() + parameters(callable));
                if (!callable.getThrownExceptions().isEmpty()) {
                    parts.add("throws " + sortedTypes(callable.getThrownExceptions()));
                }
            }
            case AnnotationMemberDeclaration element -> {
                parts.add(type(element.getType()));
                parts.add(element.getNameAsString() + "()");
            }
            case CompactConstructorDeclaration constructor -> parts
                    .add(constructor.getNameAsString() + record(constructor).getParameters()
                            .stream().map(JmlCorrespondence::parameter)
                            .collect(Collectors.joining(", ", "(", ")")));
            case EnumConstantDeclaration constant -> parts.add(constant.getNameAsString());
            default -> parts.add(declaration.getClass().getSimpleName());
        }
        return String.join(" ", parts);
    }

    private static RecordDeclaration record(CompactConstructorDeclaration constructor) {
        return (RecordDeclaration) constructor.getParentNode().orElseThrow();
    }

    /**
     * Whether a modifier is a JML modifier rather than a Java modifier. JML comments inside a
     * declaration are represented as {@link com.github.javaparser.ast.jml.doc.JmlDocModifier};
     * expanded JML keywords use names starting with {@code JML_}.
     */
    static boolean isJmlModifier(Modifier modifier) {
        return !(modifier.getKeyword() instanceof Modifier.DefaultKeyword keyword)
                || keyword.name().startsWith("JML_");
    }

    /**
     * Returns the Java modifiers that a declaration writes. A {@code .jml} declaration repeats the
     * Java modifiers as its Java declaration writes them; a modifier that the JLS implies counts
     * only where it is written. The access of a constructor of an enum class is the exception: it
     * is private with and without the modifier (JLS 8.9.2), also that of the default constructor,
     * which no file writes.
     */
    private static Set<Modifier.DefaultKeyword> modifiers(BodyDeclaration<?> declaration) {
        Set<Modifier.DefaultKeyword> result = EnumSet.noneOf(Modifier.DefaultKeyword.class);
        if (declaration instanceof NodeWithModifiers<?> withModifiers) {
            for (Modifier modifier : withModifiers.getModifiers()) {
                if (!isJmlModifier(modifier) && !modifier.containsData(JavaTransformer.ADDED_BY_KEY)
                        && modifier.getKeyword() instanceof Modifier.DefaultKeyword keyword) {
                    result.add(keyword);
                }
            }
        }
        if (declaration instanceof ConstructorDeclaration constructor
                && constructor.getAccessSpecifier() == AccessSpecifier.NONE
                && constructor.getParentNode().orElse(null) instanceof EnumDeclaration) {
            result.add(Modifier.DefaultKeyword.PRIVATE);
        }
        return result;
    }

    /**
     * Whether a type declaration declares an interface. An annotation interface is an interface
     * (JLS 9.6).
     */
    private static boolean isInterface(TypeDeclaration<?> type) {
        return type instanceof AnnotationDeclaration
                || type instanceof ClassOrInterfaceDeclaration declaration
                        && declaration.isInterface();
    }

    /**
     * Returns the types of the parameters of a method or constructor, as by
     * {@link #name(Type)}. The type of a variable arity parameter {@code T...} is the array type
     * {@code T[]} (JLS 8.4.1).
     */
    private static String parameterTypes(NodeWithParameters<?> callable) {
        return callable.getParameters().stream()
                .map(it -> name(it.getType()) + (it.isVarArgs() ? "[]" : ""))
                .collect(Collectors.joining(", ", "(", ")"));
    }

    /**
     * Returns the receiver parameter and the parameters of a method or constructor with their
     * annotations and types, without their names (JML RM §17.2).
     */
    private static String parameters(CallableDeclaration<?> callable) {
        List<String> parameters = new ArrayList<>();
        callable.getReceiverParameter().ifPresent(receiver -> parameters
                .add(annotated(annotations(receiver.getAnnotations()), type(receiver.getType()))
                    + " this"));
        for (Parameter parameter : callable.getParameters()) {
            parameters.add(parameter(parameter));
        }
        return "(" + String.join(", ", parameters) + ")";
    }

    /**
     * Returns the record components of a record header with their annotations, types and names.
     * A record component declares a field and an accessor method by its name (JLS 8.10.1).
     */
    private static String components(List<Parameter> components) {
        return components.stream().map(it -> parameter(it) + " " + it.getNameAsString())
                .collect(Collectors.joining(", ", "(", ")"));
    }

    /**
     * Returns the annotations and the type of a parameter or record component. The type of a
     * variable arity parameter {@code T...} is the array type {@code T[]} (JLS 8.4.1); the
     * annotations of the ellipsis are those of the dimension.
     */
    private static String parameter(Parameter parameter) {
        if (!parameter.isVarArgs()) {
            return annotated(annotations(parameter.getAnnotations()), type(parameter.getType()));
        }
        // the structure of typeAnnotations(Type) for an array type
        String typeAnnotations = List.of(typeAnnotations(parameter.getType()),
            annotations(parameter.getVarArgsAnnotations()).toString()).toString();
        String type = name(parameter.getType()) + "[]";
        return annotated(annotations(parameter.getAnnotations()),
            typeAnnotations.contains("@") ? typeAnnotations + " " + type : type);
    }

    private static String annotated(List<String> annotations, String text) {
        return annotations.isEmpty() ? text : String.join(" ", annotations) + " " + text;
    }

    /**
     * Returns a type with its annotations: its resolution as by {@link #name(Type)}, preceded by
     * the annotations in the type if it has any, as by {@link #typeAnnotations(Type)}.
     */
    private static String type(Type type) {
        String annotations = typeAnnotations(type);
        return annotations.contains("@") ? annotations + " " + name(type) : name(type);
    }

    /**
     * Returns the type that a type in a declaration denotes, resolved in the file of the
     * declaration as by {@link JmlScope#resolveWritten(Type)}: the qualified name of a class or
     * interface with its type arguments, a primitive type, an array type or a type variable. A
     * type that cannot be resolved is named as written.
     */
    private static String name(Type type) {
        ResolvedType resolved = JmlScope.resolveWritten(type);
        return resolved == null ? type.asString() + " (cannot be resolved)" : resolved.describe();
    }

    private static String sortedTypes(List<? extends Type> types) {
        return types.stream().map(JmlCorrespondence::type).sorted()
                .collect(Collectors.joining(", "));
    }

    /**
     * Returns the sorted descriptions of annotations: the qualified name of the annotation
     * interface and the element values ordered by name (JLS 9.7). A marker annotation has no
     * element values (JLS 9.7.2); the element value of a single-element annotation is the value
     * of the element {@code value} (JLS 9.7.3). An element with its default value counts as
     * omitted (JLS 9.6.2, 9.7.1). Element values are compared as written, except that an array
     * with one element is that element (JLS 9.7.1). An annotation interface that cannot be
     * resolved is named as written.
     */
    private static List<String> annotations(List<AnnotationExpr> annotations) {
        Set<String> result = new TreeSet<>();
        for (AnnotationExpr annotation : annotations) {
            ResolvedAnnotationDeclaration declaration = JmlScope.annotationInterface(annotation);
            Map<String, String> defaults = new TreeMap<>();
            if (declaration != null) {
                for (ResolvedAnnotationMemberDeclaration element : declaration
                        .getAnnotationMembers()) {
                    Expression value = element.getDefaultValue();
                    if (value != null) {
                        defaults.put(element.getName(), elementValue(value));
                    }
                }
            }
            Map<String, String> elements = new TreeMap<>();
            if (annotation instanceof SingleMemberAnnotationExpr single) {
                elements.put("value", elementValue(single.getMemberValue()));
            } else if (annotation instanceof NormalAnnotationExpr normal) {
                for (MemberValuePair pair : normal.getPairs()) {
                    elements.put(pair.getNameAsString(), elementValue(pair.getValue()));
                }
            }
            elements.entrySet().removeIf(it -> it.getValue().equals(defaults.get(it.getKey())));
            result.add("@" + (declaration != null ? declaration.getQualifiedName()
                    : annotation.getNameAsString())
                + (elements.isEmpty() ? ""
                        : elements.entrySet().stream()
                                .map(it -> it.getKey() + "=" + it.getValue())
                                .collect(Collectors.joining(", ", "(", ")"))));
        }
        return new ArrayList<>(result);
    }

    /**
     * Returns an element value as written. An array initializer with one element is that element:
     * a single element value of an array type denotes the array with this element (JLS 9.7.1).
     */
    private static String elementValue(Expression value) {
        return value instanceof ArrayInitializerExpr array && array.getValues().size() == 1
                ? elementValue(array.getValues().getFirst())
                : value.toString();
    }

    /**
     * Returns the annotations in a type in the structure of the type (JLS 9.7.4): for a class or
     * interface type the annotations of each name from the type outwards, then those of its type
     * arguments; for an array type those of its component type, then those of the dimension.
     */
    private static String typeAnnotations(Type type) {
        List<String> parts = new ArrayList<>();
        if (type instanceof ArrayType array) {
            parts.add(typeAnnotations(array.getComponentType()));
            parts.add(annotations(array.getAnnotations()).toString());
        } else if (type instanceof ClassOrInterfaceType named) {
            for (ClassOrInterfaceType name = named; name != null; name =
                name.getScope().orElse(null)) {
                parts.add(annotations(name.getAnnotations()).toString());
            }
            // qualifying names without annotations, such as package names, do not count
            while (!parts.isEmpty() && "[]".equals(parts.getLast())) {
                parts.removeLast();
            }
            for (Type argument : named.getTypeArguments().orElse(new NodeList<>())) {
                parts.add(typeAnnotations(argument));
            }
        } else if (type instanceof WildcardType wildcard) {
            parts.add(annotations(wildcard.getAnnotations()).toString());
            wildcard.getExtendedType().ifPresent(bound -> parts.add(typeAnnotations(bound)));
            wildcard.getSuperType().ifPresent(bound -> parts.add(typeAnnotations(bound)));
        } else {
            parts.add(annotations(type.getAnnotations()).toString());
        }
        return parts.toString();
    }
}
