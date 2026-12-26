/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;


import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.ImportDeclaration;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.RecordDeclaration;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.resolution.declarations.ResolvedAnnotationDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.resolution.types.ResolvedType;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The scope of the type names that a {@code .jml} file writes in its declaration of a type (JLS
 * 6.3, 6.4.1; JML RM §6.3, §17.2): first the class body of the Java declaration of the type, with
 * the member types of the class and of its enclosing classes, declared or inherited, also those
 * that the {@code .jml} file does not repeat; then the package and the imports of the {@code .jml}
 * file.
 * <p>
 * The first identifier of a type name is resolved in two steps. It is resolved at the Java
 * declaration; a member type of the class body is the result. Otherwise it is resolved in a
 * compilation unit that consists of the package declaration and the imports of the {@code .jml}
 * file.
 */
@NullMarked
public final class JmlScope {

    /** The scope of the {@code .jml} file that specifies the Java type declaration. */
    public static final DataKey<JmlScope> KEY = new DataKey<>() {
    };

    /** The Java declaration of the type that a {@code .jml} declaration specifies. */
    private static final DataKey<TypeDeclaration<?>> JAVA_DECLARATION = new DataKey<>() {
    };

    /** The source name of the {@code .jml} file: the URI of the file. */
    private final @Nullable String jmlFile;

    /** A compilation unit with the package declaration and the imports of the {@code .jml} file. */
    private final CompilationUnit imports;

    private JmlScope(@Nullable String jmlFile, CompilationUnit imports) {
        this.jmlFile = jmlFile;
        this.imports = imports;
    }

    /**
     * Creates the scope of a {@code .jml} file.
     *
     * @param javaUnit the compilation unit of the Java declaration, whose symbol resolver is used
     * @param jmlUnit the compilation unit of the {@code .jml} file
     * @return the scope
     */
    static JmlScope of(CompilationUnit javaUnit, CompilationUnit jmlUnit) {
        CompilationUnit imports = new CompilationUnit();
        jmlUnit.getPackageDeclaration().ifPresent(it -> imports.setPackageDeclaration(it.clone()));
        NodeList<ImportDeclaration> declarations = new NodeList<>();
        for (ImportDeclaration declaration : jmlUnit.getImports()) {
            declarations.add(declaration.clone());
        }
        imports.setImports(declarations);
        if (javaUnit.containsData(Node.SYMBOL_RESOLVER_KEY)) {
            imports.setData(Node.SYMBOL_RESOLVER_KEY, javaUnit.getData(Node.SYMBOL_RESOLVER_KEY));
        }
        String jmlFile =
            jmlUnit.getStorage().map(storage -> storage.getPath().toUri().toString()).orElse(null);
        return new JmlScope(jmlFile, imports);
    }

    /**
     * Links a Java declaration and its {@code .jml} declaration. The Java declaration stores the
     * scope of the {@code .jml} file for the JML text that is merged into it; the {@code .jml}
     * declaration stores the Java declaration for the resolution of the types it writes.
     */
    static void link(TypeDeclaration<?> java, TypeDeclaration<?> jml, JmlScope scope) {
        java.setData(KEY, scope);
        jml.setData(JAVA_DECLARATION, java);
    }

    /**
     * Resolves a type written in a declaration: a type of a {@code .jml} declaration in the scope
     * of its {@code .jml} file, a type of a Java declaration in its compilation unit.
     *
     * @return the resolved type, or {@code null} if the type cannot be resolved
     */
    static @Nullable ResolvedType resolveWritten(Type type) {
        Written written = written(type);
        try {
            return written == null ? type.resolve() : written.scope.resolve(type, written.body);
        } catch (UnsolvedSymbolException e) {
            return null;
        }
    }

    /**
     * Returns the annotation interface of an annotation written in a declaration, resolved as by
     * {@link #resolveWritten(Type)}.
     *
     * @return the annotation interface, or {@code null} if it cannot be resolved
     */
    static @Nullable ResolvedAnnotationDeclaration annotationInterface(AnnotationExpr annotation) {
        Written written = written(annotation);
        try {
            if (written == null) {
                return annotation.resolve();
            }
            ResolvedType type = written.scope.resolve(
                StaticJavaParser.parseClassOrInterfaceType(annotation.getNameAsString()),
                written.body);
            return type != null && type.isReferenceType()
                    ? type.asReferenceType().getTypeDeclaration()
                            .filter(ResolvedReferenceTypeDeclaration::isAnnotation)
                            .map(ResolvedReferenceTypeDeclaration::asAnnotation).orElse(null)
                    : null;
        } catch (UnsolvedSymbolException e) {
            return null;
        }
    }

    /**
     * Where a node of a {@code .jml} declaration is written: the scope of the {@code .jml} file
     * and the Java declaration in whose class body the node is written, or {@code null} for the
     * header of a top-level type.
     */
    private record Written(JmlScope scope, @Nullable TypeDeclaration<?> body) {
    }

    /**
     * Returns where a node is written if it is part of a {@code .jml} declaration. The header of
     * a type declaration, with its annotations and supertypes, is not part of its class body (JLS
     * 6.3). The record components of a record declaration are in the scope of the members of the
     * record class (JLS 6.3).
     *
     * @return where the node is written, or {@code null} if it is part of a Java declaration
     */
    private static @Nullable Written written(Node node) {
        Node owner = node.getParentNode().orElse(null);
        Node child = node;
        while (owner != null && !(owner instanceof TypeDeclaration<?>)) {
            child = owner;
            owner = owner.getParentNode().orElse(null);
        }
        if (owner == null || !owner.containsData(JAVA_DECLARATION)) {
            return null;
        }
        TypeDeclaration<?> java = owner.getData(JAVA_DECLARATION);
        boolean inClassBody = child instanceof BodyDeclaration<?>
                || owner instanceof RecordDeclaration && child instanceof Parameter;
        TypeDeclaration<?> body = inClassBody ? java
                : java.getParentNode().orElse(null) instanceof TypeDeclaration<?> outer ? outer
                        : null;
        return new Written(java.getData(KEY), body);
    }

    /**
     * Whether the names of a JML text are resolved in this scope: the text is written in the
     * {@code .jml} file.
     *
     * @param sourceName the source name of the JML text: the URI of its file, or {@code null}
     */
    public boolean isScopeOf(@Nullable String sourceName) {
        return jmlFile != null && jmlFile.equals(sourceName);
    }

    /**
     * Returns a type name of the {@code .jml} file with its first identifier replaced by the
     * qualified name of the type that the identifier denotes in this scope. A first identifier that
     * denotes no type, such as a package name, is kept.
     *
     * @param name the type name as written, such as {@code Helper} or {@code Outer.Base}
     * @param declaration the Java declaration in whose class body the name is written, or
     *        {@code null} if the name is written in the header of a top-level type
     * @return the name with a qualified first identifier
     */
    private String qualify(String name, @Nullable TypeDeclaration<?> declaration) {
        int dot = name.indexOf('.');
        String first = dot < 0 ? name : name.substring(0, dot);
        ResolvedType type = resolveIdentifier(first, declaration);
        if (type == null || !type.isReferenceType()) {
            return name;
        }
        return type.asReferenceType().getQualifiedName() + (dot < 0 ? "" : name.substring(dot));
    }

    /**
     * Resolves a type name of a JML text of the {@code .jml} file: its first identifier as by
     * {@link #qualify(String, TypeDeclaration)}, then the name in the compilation unit of the
     * package declaration and the imports of the {@code .jml} file. The imports of the
     * {@code .java} file do not apply to the {@code .jml} file (JLS 7.5).
     *
     * @param name the type name as written
     * @param declaration the Java declaration in whose class body the name is written
     * @return the type, or {@code null} if the name denotes no type in this scope
     */
    public @Nullable ResolvedType resolveName(String name, TypeDeclaration<?> declaration) {
        return resolveAt(qualify(name, declaration), imports);
    }

    /**
     * Returns a class or interface type in a node that denotes no type in this scope, as by
     * {@link #resolveName(String, TypeDeclaration)}, after
     * {@link #qualifyTypes(Node, TypeDeclaration)} has qualified the types of the node. A JML type
     * such as {@code \bigint} denotes a type.
     *
     * @param node the node, such as a ghost or model declaration of the {@code .jml} file
     * @return the type as written, or {@code null} if each type of the node denotes a type
     */
    public @Nullable String unresolvableType(Node node) {
        for (ClassOrInterfaceType type : node.findAll(ClassOrInterfaceType.class)) {
            boolean qualifier =
                type.getParentNode().orElse(null) instanceof ClassOrInterfaceType outer
                        && outer.getScope().orElse(null) == type;
            if (!qualifier && !type.getNameAsString().startsWith("\\")
                    && resolveAt(type.getNameWithScope(), imports) == null) {
                return type.getNameWithScope();
            }
        }
        return null;
    }

    /**
     * Replaces the first identifier of each class or interface type in a node by the qualified
     * name of the type that it denotes, as by {@link #qualify(String, TypeDeclaration)}. A JML
     * type such as {@code \bigint} is kept. Each type in the node has a parent.
     *
     * @param node the node, such as a ghost or model declaration of the {@code .jml} file
     * @param declaration the Java declaration in whose class body the node is written, or
     *        {@code null} if the node is written in the header of a top-level type
     */
    public void qualifyTypes(Node node, @Nullable TypeDeclaration<?> declaration) {
        for (ClassOrInterfaceType type : node.findAll(ClassOrInterfaceType.class)) {
            if (type.getScope().isPresent() || type.getNameAsString().startsWith("\\")) {
                continue;
            }
            ResolvedType resolved = resolveIdentifier(type.getNameAsString(), declaration);
            if (resolved != null && resolved.isReferenceType()) {
                ClassOrInterfaceType qualified = StaticJavaParser
                        .parseClassOrInterfaceType(resolved.asReferenceType().getQualifiedName());
                type.getTypeArguments().ifPresent(qualified::setTypeArguments);
                type.replace(qualified);
            }
        }
    }

    /**
     * Resolves a type that the {@code .jml} file writes. A clone of the type is qualified as by
     * {@link #qualifyTypes(Node, TypeDeclaration)} and resolved.
     *
     * @param type the type as written
     * @param declaration the Java declaration in whose class body the type is written, or
     *        {@code null} if the type is written in the header of a top-level type
     * @return the resolved type, or {@code null} if the type cannot be resolved
     */
    private @Nullable ResolvedType resolve(Type type, @Nullable TypeDeclaration<?> declaration) {
        VariableDeclarator holder = new VariableDeclarator(type.clone(), "holder");
        qualifyTypes(holder, declaration);
        Type qualified = holder.getType();
        qualified.setParentNode(imports);
        try {
            return qualified.resolve();
        } catch (UnsolvedSymbolException e) {
            return null;
        } finally {
            detach(qualified);
        }
    }

    /** Detaches a temporary node from its parent; JavaParser represents no parent as null. */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private static void detach(Node node) {
        node.setParentNode(null);
    }

    private @Nullable ResolvedType resolveIdentifier(String identifier,
            @Nullable TypeDeclaration<?> declaration) {
        if (declaration != null) {
            ResolvedType inClass = resolveAt(identifier, declaration);
            if (inClass != null && isInClassBody(inClass, declaration)) {
                return inClass;
            }
        }
        return resolveAt(identifier, imports);
    }

    /**
     * Resolves a type name at a node: a temporary type is attached to the node for the resolution.
     *
     * @param name the type name as written
     * @param node the node in whose scope the name is resolved
     * @return the type, or {@code null} if the name denotes no type at the node
     */
    public static @Nullable ResolvedType resolveAt(String name, Node node) {
        ClassOrInterfaceType type = new ClassOrInterfaceType(null, name);
        type.setParentNode(node);
        try {
            return type.resolve();
        } catch (UnsolvedSymbolException e) {
            return null;
        } finally {
            detach(type);
        }
    }

    /**
     * Whether a type that a name denotes at a Java declaration is a member type of the class body:
     * a member type of the class or of an enclosing class, declared or inherited, or a type
     * variable. The qualified name of a member type is the qualified name of the type that
     * declares it followed by its simple name.
     */
    private static boolean isInClassBody(ResolvedType type, TypeDeclaration<?> declaration) {
        if (type.isTypeVariable()) {
            return true;
        }
        if (!type.isReferenceType()) {
            return false;
        }
        String name = type.asReferenceType().getQualifiedName();
        int dot = name.lastIndexOf('.');
        if (dot < 0) {
            return false;
        }
        String containerName = name.substring(0, dot);
        for (Node node = declaration; node instanceof TypeDeclaration<?> enclosing; node =
            node.getParentNode().orElse(null)) {
            ResolvedReferenceTypeDeclaration resolved = enclosing.resolve();
            if (resolved.getQualifiedName().equals(containerName)) {
                return true;
            }
            try {
                for (ResolvedReferenceType ancestor : resolved.getAllAncestors()) {
                    if (ancestor.getQualifiedName().equals(containerName)) {
                        return true;
                    }
                }
            } catch (UnsolvedSymbolException e) {
                // a supertype that cannot be resolved has no member types in scope
            }
        }
        return false;
    }
}
