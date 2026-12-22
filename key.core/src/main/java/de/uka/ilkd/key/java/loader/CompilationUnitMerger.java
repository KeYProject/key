/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Optional;
import java.util.Set;
import java.util.function.Consumer;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Stream;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.java.transformations.pipeline.JavaTransformer;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.jml.NodeWithContracts;
import com.github.javaparser.ast.jml.body.JmlClassLevelDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import com.github.javaparser.ast.jml.doc.JmlDocType;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.nodeTypes.NodeWithOptionalBlockStmt;
import com.github.javaparser.ast.nodeTypes.NodeWithParameters;
import org.jspecify.annotations.Nullable;

import static org.key_project.util.parsing.Position.UNDEFINED;

/**
 * Resolves clashes between compilation units that declare the same top-level type, and merges
 * the {@code .jml} declaration of a type into its Java declaration.
 * <p>
 * A type may be declared only once in Java source code. If two Java units declare the same type,
 * the load is aborted with a {@link BuildingExceptions} that names both files: silently picking
 * one of two implementations would verify the wrong code.
 * <p>
 * A {@code .jml} file is not a second declaration but the specification of the Java declaration
 * (JML Reference Manual, chapter 17); at most one {@code .jml} file per class is allowed (JML RM
 * §17.1), and it has the package declaration of the {@code .java} file, as written (JML RM
 * §17.2). Each declaration of a {@code .jml} declaration corresponds to a Java declaration, with
 * the same name, types, non-JML modifiers and annotations (JML RM §17.2, see
 * {@link JmlCorrespondence}); ghost and model declarations are written inside JML comments (JML RM
 * §3.5). A {@code .jml} file may also specify the declarations that a type declares implicitly,
 * such as the accessor methods of a record (JML RM §5.1.2, §10.6.1); their JML waits until KeY has
 * added them, see {@link #attachPendingJml(TypeDeclaration)}. The Java declaration stays the
 * declaration of the merged type, with its modifiers, types, parameter names, bodies and
 * initializers. The
 * {@code .jml} declaration contributes its JML modifiers and the JML comments before its
 * declarations; its specification cases refer to its parameter names, which are stored under
 * {@link JMLTransformer#KEY_SPEC_PARAMETER_NAMES}.
 * <p>
 * The JML of a {@code .jml} declaration replaces the JML of the Java declaration except JML
 * statements inside method bodies (JML RM §17.3). The {@code .jml} file of a {@code .java} file,
 * the file with the same package and name (JML RM §17.1), replaces all JML of the {@code .java}
 * file: a type of the {@code .java} file without {@code .jml} declaration gets default
 * specifications. This {@code .jml} file declares the public type of the {@code .java} file (JML
 * RM §17.2).
 * <p>
 * A {@code .jml} file that specifies no Java type declares its types itself, as the {@code .jml}
 * file of a class without Java source; such a declaration is used as-is. A {@code .jml} file that
 * specifies a Java type may not declare another type without Java declaration (JML RM §17.2).
 * <p>
 * KeY reads the boot class path, the class path and the Java source one after the other and merges
 * the units of each source separately. A {@code .jml} file is merged only with a Java declaration
 * of its own source. A type that two sources declare, one of them only by a {@code .jml} file, is
 * reported as an error.
 */
public final class CompilationUnitMerger {

    /**
     * Marks a compilation unit whose file has no package declaration: KeY gives it the package of
     * its folder. A {@code .jml} file and its {@code .java} file are compared by their package
     * declarations as written (JML RM §17.2).
     */
    public static final DataKey<Boolean> PACKAGE_OF_FOLDER = new DataKey<>() {
    };

    private CompilationUnitMerger() {
    }

    /**
     * Merges the compilation units of one source and removes the declarations that are overlaid
     * by a JML file.
     *
     * @param units the compilation units of the source, in classpath order
     * @param otherSources the merged compilation units of the sources read before: the boot class
     *        path before the class path, both before the Java source
     * @return the units in their original order, without the {@code .jml} files whose types are
     *         merged or that declare no type
     * @throws BuildingExceptions if the units contain duplicate Java declarations, several JML
     *         files for one type, an invalid JML overlay, or a type that another source declares
     *         while one of the two sources declares it only by a JML file
     */
    public static List<CompilationUnit> merge(List<CompilationUnit> units,
            List<CompilationUnit> otherSources) {
        Map<String, List<Declaration>> declarationsByName = declarationsByName(units);
        Map<String, List<Declaration>> declarationsOfOtherSources =
            declarationsByName(otherSources);

        List<BuildingIssue> issues = new ArrayList<>();
        List<Overlay> overlays = new ArrayList<>();
        for (Map.Entry<String, List<Declaration>> entry : declarationsByName.entrySet()) {
            List<Declaration> java = entry.getValue().stream().filter(it -> !it.jml).toList();
            List<Declaration> jml = entry.getValue().stream().filter(it -> it.jml).toList();
            List<BuildingIssue> found = pairingIssues(entry.getKey(), java, jml,
                declarationsOfOtherSources.getOrDefault(entry.getKey(), List.of()),
                declarationsByName);
            issues.addAll(found);
            if (found.isEmpty() && !java.isEmpty() && !jml.isEmpty()) {
                // one Java declaration and one .jml declaration; the Java declaration is the base
                Overlay overlay = new Overlay(java.getFirst(), jml.getFirst());
                JmlScope.link(overlay.java.declaration, overlay.jml.declaration,
                    JmlScope.of(overlay.java.unit, overlay.jml.unit));
                overlays.add(overlay);
            }
        }

        replaceFileJml(units, issues);
        Set<CompilationUnit> checkedJmlUnits = Collections.newSetFromMap(new IdentityHashMap<>());
        for (Overlay overlay : overlays) {
            String javaPackage = writtenPackage(overlay.java.unit);
            String jmlPackage = writtenPackage(overlay.jml.unit);
            if (checkedJmlUnits.add(overlay.jml.unit) && !javaPackage.equals(jmlPackage)) {
                issues.add(issue(overlay.jml.unit, overlay.jml.unit, "The .jml file '"
                    + source(overlay.jml.unit) + "' " + jmlPackage + ", its .java file '"
                    + source(overlay.java.unit) + "' " + javaPackage + ". A .jml file has the "
                    + "same package declaration as its .java file (JML RM §17.2)."));
            }
            stripJml(overlay.java.declaration);
            moveTypeDocs(overlay.java, overlay.jml);
            mergeType(overlay.java.declaration, overlay.jml.declaration, overlay.jml.unit, issues);
        }

        if (!issues.isEmpty()) {
            throw new BuildingExceptions(issues);
        }
        Set<TypeDeclaration<?>> removed = Collections.newSetFromMap(new IdentityHashMap<>());
        overlays.forEach(it -> removed.add(it.jml.declaration));
        List<CompilationUnit> result = new ArrayList<>(units.size());
        for (CompilationUnit unit : units) {
            unit.getTypes().removeIf(removed::contains);
            // a .jml file whose types are merged, or that declares no type, has nothing left to
            // load; a .java file stays as it is
            if (!unit.getTypes().isEmpty() || !isJml(unit)) {
                result.add(unit);
            }
        }
        return result;
    }

    /**
     * Checks that no {@code .jml} file of the Java source remains after the merge. Such a file
     * specifies types that no {@code .java} file of the Java source declares; KeY reads no
     * {@code .class} files, so it would read the {@code .jml} file as the implementation of these
     * types. Every {@code .jml} file has a corresponding {@code .java} or {@code .class} file
     * (JML RM §17.2).
     *
     * @param merged the merged compilation units of the Java source
     * @throws BuildingExceptions for each {@code .jml} file among them
     */
    public static void checkJavaFiles(List<CompilationUnit> merged) {
        List<BuildingIssue> issues = new ArrayList<>();
        for (CompilationUnit unit : merged) {
            if (isJml(unit)) {
                issues.add(issue(unit, unit.getType(0), "The .jml file '" + source(unit)
                    + "' specifies types that no .java file of the Java source declares "
                    + "(JML RM §17.2)."));
            }
        }
        if (!issues.isEmpty()) {
            throw new BuildingExceptions(issues);
        }
    }

    /**
     * Returns the top-level type declarations of compilation units, grouped by their fully
     * qualified names in the order of the units. A JML document before a type declaration declares
     * no type.
     */
    private static Map<String, List<Declaration>> declarationsByName(
            List<CompilationUnit> units) {
        Map<String, List<Declaration>> result = new LinkedHashMap<>();
        for (CompilationUnit unit : units) {
            boolean jml = isJml(unit);
            for (TypeDeclaration<?> declaration : unit.getTypes()) {
                if (declaration instanceof JmlDocType) {
                    continue;
                }
                declaration.getFullyQualifiedName()
                        .ifPresent(
                            name -> result.computeIfAbsent(name, ignored -> new ArrayList<>())
                                    .add(new Declaration(unit, declaration, jml)));
            }
        }
        return result;
    }

    /**
     * Returns the errors in the declarations of a type in this source: more than one Java
     * declaration or {@code .jml} declaration; a declaration in another source while one of the
     * two sources declares the type only by a {@code .jml} file, whose declaration would replace
     * the class instead of specifying it; or a {@code .jml} declaration without Java declaration in
     * a {@code .jml} file that specifies a Java type (JML RM §17.2).
     *
     * @param typeName the fully qualified name of the type
     * @param java the Java declarations of the type in this source
     * @param jml the {@code .jml} declarations of the type in this source
     * @param other the declarations of the type in the other sources
     * @param declarationsByName the declarations of this source by type name
     * @return the errors; empty if the declarations can be merged
     */
    private static List<BuildingIssue> pairingIssues(String typeName, List<Declaration> java,
            List<Declaration> jml, List<Declaration> other,
            Map<String, List<Declaration>> declarationsByName) {
        List<BuildingIssue> result = new ArrayList<>();
        for (Declaration duplicate : java.subList(Math.min(1, java.size()), java.size())) {
            result.add(new BuildingIssue("Duplicate class '" + typeName + "' is declared in '"
                + source(java.getFirst().unit) + "' and in '" + source(duplicate.unit)
                + "'. Java sources must declare every class exactly once.", null, false,
                UNDEFINED, source(duplicate.unit)));
        }
        for (Declaration duplicate : jml.subList(Math.min(1, jml.size()), jml.size())) {
            result.add(new BuildingIssue("Class '" + typeName
                + "' has more than one JML specification file: '" + source(jml.getFirst().unit)
                + "' and '" + source(duplicate.unit)
                + "'. JML allows at most one .jml file per class.", null, false, UNDEFINED,
                source(duplicate.unit)));
        }
        if (!result.isEmpty()) {
            return result;
        }
        if (!other.isEmpty() && (java.isEmpty() || other.stream().allMatch(it -> it.jml))) {
            Declaration specification = java.isEmpty() ? jml.getFirst() : other.getFirst();
            Declaration declaration = java.isEmpty() ? other.getFirst() : java.getFirst();
            result.add(issue(specification.unit, specification.declaration, "The .jml file '"
                + source(specification.unit) + "' specifies type '" + typeName
                + "', which is declared in '" + source(declaration.unit) + "'. A .jml file is "
                + "merged only with a declaration of the same source: the Java source, the class "
                + "path or the boot class path."));
        } else if (java.isEmpty() && other.isEmpty()) {
            Declaration jmlOnly = jml.getFirst();
            boolean specifiesJavaTypes = jmlOnly.unit.getTypes().stream()
                    .anyMatch(type -> type.getFullyQualifiedName().map(declarationsByName::get)
                            .orElse(List.of()).stream().anyMatch(it -> !it.jml));
            if (specifiesJavaTypes) {
                result.add(issue(jmlOnly.unit, jmlOnly.declaration, "Type '" + typeName
                    + "' in '" + source(jmlOnly.unit) + "' has no Java declaration, and the file "
                    + "specifies Java types (JML RM §17.2)."));
            }
        }
        return result;
    }

    /**
     * Applies the rules for the {@code .jml} file of a {@code .java} file, the file with the
     * same package and name (JML RM §17.1): it declares the public types of the {@code .java} file
     * (JML RM §17.2), and it replaces all JML of the {@code .java} file (JML RM §17.3).
     */
    private static void replaceFileJml(List<CompilationUnit> units, List<BuildingIssue> issues) {
        Map<String, List<CompilationUnit>> javaUnits = new LinkedHashMap<>();
        for (CompilationUnit unit : units) {
            if (!isJml(unit)) {
                fileName(unit).ifPresent(
                    name -> javaUnits.computeIfAbsent(name, ignored -> new ArrayList<>())
                            .add(unit));
            }
        }
        for (CompilationUnit jml : units) {
            if (!isJml(jml)) {
                continue;
            }
            for (CompilationUnit java : fileName(jml).map(javaUnits::get).orElse(List.of())) {
                for (TypeDeclaration<?> type : java.getTypes()) {
                    boolean declared = jml.getTypes().stream().anyMatch(
                        it -> !(it instanceof JmlDocType)
                                && it.getNameAsString().equals(type.getNameAsString()));
                    if (!(type instanceof JmlDocType) && type.isPublic() && !declared) {
                        issues.add(issue(jml, jml, "The .jml file '" + source(jml)
                            + "' does not declare the public type '" + type.getNameAsString()
                            + "' of '" + source(java) + "'. The .jml file of a .java file "
                            + "declares its public type."));
                    }
                }
                stripJml(java);
            }
        }
    }

    /**
     * Returns the package declaration of a compilation unit as written in its file, as a phrase:
     * {@code declares package pk} or {@code has no package declaration}. A file without package
     * declaration has the package of its folder in KeY, see {@link #PACKAGE_OF_FOLDER}.
     */
    private static String writtenPackage(CompilationUnit unit) {
        return unit.containsData(PACKAGE_OF_FOLDER) || unit.getPackageDeclaration().isEmpty()
                ? "has no package declaration"
                : "declares package " + unit.getPackageDeclaration().get().getNameAsString();
    }

    /**
     * Returns the qualified name of the file of a compilation unit without its extension: the
     * package and the file name, such as {@code pk.U} for {@code pk/U.java} and {@code pk/U.jml}.
     */
    private static Optional<String> fileName(CompilationUnit unit) {
        return unit.getPrimaryTypeName().map(
            name -> unit.getPackageDeclaration().map(it -> it.getNameAsString() + ".").orElse("")
                    + name);
    }

    /**
     * Removes the JML of Java declarations (JML RM §17.3): the JML comments before the types of a
     * compilation unit and in the body of a type, and the JML modifiers of a type, of its record
     * components, of its members and of their parameters. JML statements inside method bodies
     * stay.
     *
     * @param node a compilation unit, a type declaration or one of their declarations
     */
    private static void stripJml(Node node) {
        if (node instanceof CompilationUnit unit) {
            unit.getTypes().removeIf(JmlDocType.class::isInstance);
            unit.getTypes().forEach(CompilationUnitMerger::stripJml);
            return;
        }
        if (node instanceof NodeWithModifiers<?> withModifiers) {
            withModifiers.getModifiers().removeIf(JmlCorrespondence::isJmlModifier);
        }
        if (node instanceof NodeWithParameters<?> withParameters) {
            withParameters.getParameters().forEach(CompilationUnitMerger::stripJml);
        }
        if (node instanceof TypeDeclaration<?> type) {
            type.getMembers().removeIf(JmlDocDeclaration.class::isInstance);
            type.getMembers().forEach(CompilationUnitMerger::stripJml);
        }
    }

    /**
     * Replaces the JML comments before a top-level Java declaration by those before its
     * {@code .jml} declaration. A JML comment before a top-level type is a {@link JmlDocType} in
     * the types of its compilation unit; {@link JMLTransformer} reads it as JML modifiers of the
     * type that follows it.
     */
    private static void moveTypeDocs(Declaration java, Declaration jml) {
        NodeList<TypeDeclaration<?>> javaTypes = java.unit.getTypes();
        int javaIndex = javaTypes.indexOf(java.declaration);
        while (javaIndex > 0 && javaTypes.get(javaIndex - 1) instanceof JmlDocType) {
            javaTypes.remove(--javaIndex);
        }
        NodeList<TypeDeclaration<?>> jmlTypes = jml.unit.getTypes();
        int jmlIndex = jmlTypes.indexOf(jml.declaration);
        while (jmlIndex > 0 && jmlTypes.get(jmlIndex - 1) instanceof JmlDocType doc) {
            jmlTypes.remove(--jmlIndex);
            javaTypes.add(javaIndex, fromJmlFile(doc, jml.unit));
        }
    }

    /**
     * Merges the {@code .jml} declaration of a type into its Java declaration: the declarations
     * correspond, and the JML of the type and of each declaration in its body moves to the Java
     * declaration.
     */
    private static void mergeType(TypeDeclaration<?> java, TypeDeclaration<?> jml,
            CompilationUnit jmlUnit, List<BuildingIssue> issues) {
        if (!correspond(java, jml, jmlUnit, issues)) {
            return;
        }
        transferJml(jml, java, jmlUnit, issues);
        // keep the Java documentation, the .jml declaration only supplies specifications
        if (java.getComment().isEmpty()) {
            jml.getComment().ifPresent(java::setComment);
        }
        splitFields(java, jml);
        Set<BodyDeclaration<?>> withJml = Collections.newSetFromMap(new IdentityHashMap<>());

        Set<String> keys = new LinkedHashSet<>();
        if (java instanceof EnumDeclaration javaEnum && jml instanceof EnumDeclaration jmlEnum) {
            for (EnumConstantDeclaration constant : jmlEnum.getEntries()) {
                String key = JmlCorrespondence.key(constant);
                if (!keys.add(key)) {
                    issues.add(declaredTwice(key, constant, jmlUnit));
                    continue;
                }
                Optional<EnumConstantDeclaration> javaConstant = javaEnum.getEntries().stream()
                        .filter(it -> it.getNameAsString().equals(constant.getNameAsString()))
                        .findFirst();
                if (javaConstant.isEmpty()) {
                    issues.add(noJavaDeclaration(key, constant, java, jmlUnit));
                    continue;
                }
                correspond(javaConstant.get(), constant, jmlUnit, issues);
                // the arguments and the class body of an enum constant implement it (JLS 8.9.1)
                if (!constant.getArguments().isEmpty()) {
                    issues.add(implementation(constant, constant.getArguments().getFirst(),
                        "arguments", jmlUnit));
                } else if (!constant.getClassBody().isEmpty()) {
                    issues.add(implementation(constant, constant.getClassBody().getFirst(),
                        "a class body", jmlUnit));
                }
            }
        }
        // the JML comments before the next member that the Java file declares
        List<BodyDeclaration<?>> docs = new ArrayList<>();
        for (BodyDeclaration<?> member : jml.getMembers()) {
            if (member instanceof JmlDocDeclaration) {
                docs.add(member);
                continue;
            }
            if (member instanceof InitializerDeclaration initializer) {
                issues.add(issue(jmlUnit, member, "The JML declaration of "
                    + JmlCorrespondence.key(jml) + " has "
                    + (initializer.isStatic() ? "a static" : "an instance")
                    + " initializer. A JML redeclaration of a Java class has no initializers "
                    + "(JML RM §17.2)."));
                continue;
            }
            String key = JmlCorrespondence.key(member);
            // a field declaration declares one field per variable (JLS 8.3)
            Optional<String> duplicate = (member instanceof FieldDeclaration field
                    ? variables(field).stream().map(it -> "field " + it)
                    : Stream.ofNullable(key)).filter(it -> !keys.add(it)).findFirst();
            if (duplicate.isPresent()) {
                issues.add(declaredTwice(duplicate.get(), member, jmlUnit));
                docs.clear();
                continue;
            }
            BodyDeclaration<?> counterpart = counterpart(java, member);
            if (counterpart instanceof TypeDeclaration<?> nestedJava
                    && member instanceof TypeDeclaration<?> nestedJml) {
                insertDocs(java, counterpart, docs, jmlUnit);
                JmlScope.link(nestedJava, nestedJml, java.getData(JmlScope.KEY));
                mergeType(nestedJava, nestedJml, jmlUnit, issues);
            } else {
                // JML RM §17.2: the .jml declaration of a Java method, constructor or field has
                // no body and no initializer
                Optional<? extends Node> implementation =
                    member instanceof NodeWithOptionalBlockStmt<?> callable ? callable.getBody()
                            : member instanceof CompactConstructorDeclaration compact
                                    ? compact.getBody().getStatements().stream().findFirst()
                                    : member instanceof FieldDeclaration field
                                            ? field.getVariables().stream()
                                                    .flatMap(it -> it.getInitializer().stream())
                                                    .findFirst()
                                            : Optional.empty();
                implementation.ifPresent(it -> issues.add(implementation(member, it,
                    member instanceof FieldDeclaration ? "an initializer"
                            : member instanceof CompactConstructorDeclaration
                                    ? "statements in its body"
                                    : "a body",
                    jmlUnit)));
                if (counterpart == null) {
                    // a declaration that the Java type declares implicitly exists only after the
                    // transformation of the Java declaration; its JML comments keep their place
                    // in the class body, which orders the initializers of ghost fields
                    pendingJml(java).add(new PendingJml(member, jmlUnit,
                        JmlCorrespondence.key(member), JmlCorrespondence.describe(member)));
                    docs.stream().filter(it -> !it.containsData(SPECIFIES))
                            .forEach(it -> it.setData(SPECIFIES, member));
                    continue;
                } else {
                    if (member instanceof FieldDeclaration field
                            && counterpart instanceof FieldDeclaration javaField
                            && !group(field).equals(variables(javaField))) {
                        // KeY keeps the field declarations of the Java file (JLS 8.3)
                        if (field.getModifiers().stream()
                                .anyMatch(JmlCorrespondence::isJmlModifier)) {
                            issues.add(regrouped(field, javaField, jmlUnit));
                        }
                        // the JML transformation checks the JML modifiers of these comments
                        docs.forEach(doc -> doc.setData(JMLTransformer.KEY_FIELD_GROUP,
                            group(field)));
                    }
                    insertDocs(java, counterpart, docs, jmlUnit);
                    correspond(counterpart, member, jmlUnit, issues);
                    // the variables of a field declaration that stays whole have the same JML
                    if (withJml.add(counterpart)) {
                        transferJml(member, counterpart, jmlUnit, issues);
                    }
                }
            }
            docs.clear();
        }
        // JML comments without a following declaration are class-level specifications
        insertDocs(java, null, docs, jmlUnit);
    }

    /**
     * Returns the parameters of a method or constructor. The parameters of a compact constructor
     * are those of the canonical constructor it declares: one for each record component, with its
     * name (JLS 8.10.4.2); their JML is that of the record components.
     *
     * @return the parameters, or {@code null} for a declaration without parameters
     */
    private static @Nullable List<Parameter> parameters(BodyDeclaration<?> declaration) {
        return declaration instanceof NodeWithParameters<?> callable ? callable.getParameters()
                : declaration instanceof CompactConstructorDeclaration constructor
                        && constructor.getParentNode()
                                .orElse(null) instanceof RecordDeclaration record
                                        ? record.getParameters()
                                        : null;
    }

    /**
     * The JML of a {@code .jml} declaration without written Java declaration. The JML comments
     * before it are members of the Java declaration, marked with {@link #SPECIFIES}. The key and
     * the description are those of the {@code .jml} declaration, see {@link JmlCorrespondence};
     * they are taken while the merge resolves names.
     */
    private record PendingJml(BodyDeclaration<?> declaration, CompilationUnit jmlUnit,
            @Nullable String key, String description) {
    }

    /**
     * The {@code .jml} declaration without written Java declaration before which a JML comment
     * stands.
     */
    private static final DataKey<BodyDeclaration<?>> SPECIFIES = new DataKey<>() {
    };

    /** The JML modifier errors of a {@code .jml} declaration without written Java declaration. */
    private static final DataKey<BuildingExceptions> MODIFIER_ERRORS = new DataKey<>() {
    };

    private static final DataKey<List<PendingJml>> PENDING_JML = new DataKey<>() {
    };

    private static List<PendingJml> pendingJml(TypeDeclaration<?> java) {
        if (!java.containsData(PENDING_JML)) {
            java.setData(PENDING_JML, new ArrayList<>());
        }
        return java.getData(PENDING_JML);
    }

    /**
     * The JML comments of a {@code .jml} declaration and the member that the type declares
     * implicitly and that they specify, see {@link #attachPendingJml(TypeDeclaration)}.
     *
     * @param member the member that the type declares implicitly
     * @param docs the JML comments before the {@code .jml} declaration, members of the type
     */
    public record ImplicitMemberJml(BodyDeclaration<?> member, List<BodyDeclaration<?>> docs) {
    }

    /**
     * Attaches the JML of the {@code .jml} declarations without written Java declaration to the
     * members that the type declares implicitly, such as the accessor methods and the canonical
     * constructor of a record (JLS 8.10.3, 8.10.4; JML RM §5.1.2) or the default constructor of a
     * class (JLS 8.8.9; JML RM §10.6.1). The transformation of the type has added these members as
     * KeY declares them and marked them with {@link JavaTransformer#IMPLICITLY_DECLARED}. A
     * {@code .jml} declaration corresponds to the marked member with its key; a {@code .jml}
     * declaration without one has no Java declaration. This method transfers the JML modifiers
     * and the parameter names; the JML comments are returned for the JML transformation.
     *
     * @param type the transformed type
     * @return the JML comments of each member that a {@code .jml} declaration specifies
     * @throws BuildingExceptions if a {@code .jml} declaration does not correspond to the
     *         member with its key or if there is none
     */
    public static List<ImplicitMemberJml> attachPendingJml(TypeDeclaration<?> type) {
        if (!type.containsData(PENDING_JML)) {
            return List.of();
        }
        List<BuildingIssue> issues = new ArrayList<>();
        List<ImplicitMemberJml> result = new ArrayList<>();
        for (PendingJml pending : type.getData(PENDING_JML)) {
            BodyDeclaration<?> target = type.getMembers().stream()
                    .filter(it -> it.containsData(JavaTransformer.IMPLICITLY_DECLARED)
                            && Objects.equals(pending.key(), JmlCorrespondence.key(it)))
                    .findFirst().orElse(null);
            if (target == null) {
                issues.add(noJavaDeclaration(pending.key(), pending.declaration(), type,
                    pending.jmlUnit()));
                continue;
            }
            String description = JmlCorrespondence.describe(target);
            if (!description.equals(pending.description())) {
                issues.add(doesNotCorrespond(pending.key(), pending.declaration(), description,
                    pending.description(), pending.jmlUnit()));
                continue;
            }
            if (pending.declaration().containsData(MODIFIER_ERRORS)) {
                throw pending.declaration().getData(MODIFIER_ERRORS);
            }
            transferJml(pending.declaration(), target, pending.jmlUnit(), issues);
            if (pending.declaration() instanceof NodeWithContracts<?> from
                    && target instanceof NodeWithContracts<?> to) {
                new ArrayList<>(from.getContracts()).forEach(to::addContract);
            }
            result.add(new ImplicitMemberJml(target, type.getMembers().stream()
                    .filter(it -> it.containsData(SPECIFIES)
                            && it.getData(SPECIFIES) == pending.declaration())
                    .toList()));
        }
        type.removeData(PENDING_JML);
        if (!issues.isEmpty()) {
            throw new BuildingExceptions(issues);
        }
        return result;
    }

    /**
     * Translates the JML of the {@code .jml} declarations without written Java declaration. They
     * are not part of the merged compilation unit, whose JML would be attached to another member.
     * Each is processed with its JML comments in a type of its own. The ghost and model
     * declarations of these comments become members of the Java type again.
     *
     * @param unit a merged compilation unit
     * @param processJml translates the JML of a compilation unit
     */
    public static void processPendingJml(CompilationUnit unit,
            Consumer<CompilationUnit> processJml) {
        for (TypeDeclaration<?> type : unit.findAll(TypeDeclaration.class)) {
            if (!type.containsData(PENDING_JML)) {
                continue;
            }
            for (PendingJml pending : type.getData(PENDING_JML)) {
                BodyDeclaration<?> declaration = pending.declaration();
                List<BodyDeclaration<?>> docs = type.getMembers().stream()
                        .filter(it -> it.containsData(SPECIFIES)
                                && it.getData(SPECIFIES) == declaration)
                        .toList();
                docs.forEach(Node::remove);

                TypeDeclaration<?> holder =
                    (TypeDeclaration<?>) declaration.getParentNode().orElseThrow();
                holder = holder.clone();
                NodeList<BodyDeclaration<?>> members = new NodeList<>(docs);
                members.add(declaration);
                holder.setMembers(members);
                CompilationUnit holderUnit = new CompilationUnit();
                pending.jmlUnit().getStorage()
                        .ifPresent(it -> holderUnit.setStorage(it.getPath()));
                holderUnit.addType(holder);
                try {
                    // reported only if the type declares the member, see attachPendingJml
                    JmlModifierCheck.check(holderUnit);
                } catch (BuildingExceptions e) {
                    declaration.setData(MODIFIER_ERRORS, e);
                }
                processJml.accept(holderUnit);

                for (BodyDeclaration<?> member : new ArrayList<>(holder.getMembers())) {
                    if (member instanceof JmlClassLevelDeclaration<?>) {
                        type.addMember(fromJmlFile(member, pending.jmlUnit()));
                    }
                }
                if (declaration instanceof NodeWithContracts<?> specified) {
                    specified.getContracts()
                            .forEach(it -> fromJmlFile(it, pending.jmlUnit()));
                }
            }
        }
    }

    private static BuildingIssue noJavaDeclaration(@Nullable String key,
            BodyDeclaration<?> member, TypeDeclaration<?> java, CompilationUnit jmlUnit) {
        return issue(jmlUnit, member, "The JML declaration of " + key
            + " in '" + source(jmlUnit) + "' has no corresponding Java declaration in '"
            + java.findCompilationUnit().map(CompilationUnitMerger::source).orElse("")
            + "'. A .jml file adds declarations only as ghost or model declarations inside JML "
            + "comments (JML RM §17.2).");
    }

    private static BuildingIssue declaredTwice(String key, BodyDeclaration<?> member,
            CompilationUnit jmlUnit) {
        return issue(jmlUnit, member,
            "The .jml file '" + source(jmlUnit) + "' declares " + key + " twice.");
    }

    /**
     * Returns the issue that a {@code .jml} declaration implements its Java declaration.
     *
     * @param member the {@code .jml} declaration
     * @param implementation the node that implements it, such as its body
     * @param what what implements it, such as {@code "a body"}
     */
    private static BuildingIssue implementation(BodyDeclaration<?> member, Node implementation,
            String what, CompilationUnit jmlUnit) {
        return issue(jmlUnit, implementation, "The JML declaration of "
            + JmlCorrespondence.key(member) + " has " + what
            + ". A .jml file does not implement a Java declaration.");
    }

    /**
     * Checks that a {@code .jml} declaration corresponds to its Java declaration (JML RM §17.2),
     * as by {@link JmlCorrespondence#describe(BodyDeclaration)}.
     *
     * @return whether the declarations correspond
     */
    private static boolean correspond(BodyDeclaration<?> java, BodyDeclaration<?> jml,
            CompilationUnit jmlUnit, List<BuildingIssue> issues) {
        if (java instanceof FieldDeclaration javaField
                && jml instanceof FieldDeclaration jmlField) {
            // each variable declares a field (JLS 8.3)
            for (VariableDeclarator variable : jmlField.getVariables()) {
                String javaDescription = JmlCorrespondence.describe(javaField,
                    javaField.getVariables().stream()
                            .filter(it -> it.getNameAsString().equals(variable.getNameAsString()))
                            .findFirst().orElseThrow());
                String jmlDescription = JmlCorrespondence.describe(jmlField, variable);
                if (!javaDescription.equals(jmlDescription)) {
                    issues.add(doesNotCorrespond(JmlCorrespondence.key(jml), jml,
                        javaDescription, jmlDescription, jmlUnit));
                    return false;
                }
            }
            return true;
        }
        String javaDescription = JmlCorrespondence.describe(java);
        String jmlDescription = JmlCorrespondence.describe(jml);
        if (javaDescription.equals(jmlDescription)) {
            return true;
        }
        issues.add(doesNotCorrespond(JmlCorrespondence.key(jml), jml, javaDescription,
            jmlDescription, jmlUnit));
        return false;
    }

    /**
     * Returns the issue that a {@code .jml} declaration does not correspond to its Java
     * declaration.
     *
     * @param key the key of the {@code .jml} declaration, see
     *        {@link JmlCorrespondence#key(BodyDeclaration)}
     */
    private static BuildingIssue doesNotCorrespond(@Nullable String key, BodyDeclaration<?> jml,
            String javaDescription, String jmlDescription, CompilationUnit jmlUnit) {
        return issue(jmlUnit, jml, "The JML declaration of " + key
            + " does not correspond to its Java declaration (JML RM §17.2): Java declares '"
            + javaDescription + "', the .jml file declares '" + jmlDescription + "'.");
    }

    /**
     * Returns the Java declaration that a declaration of a {@code .jml} file can correspond to:
     * the declaration in the body of the Java type with the same key, see
     * {@link JmlCorrespondence#key(BodyDeclaration)}. A declaration that the Java type declares
     * implicitly has no counterpart here; see {@link #attachPendingJml(TypeDeclaration)}.
     *
     * @return the Java declaration, or {@code null} if there is none
     */
    private static @Nullable BodyDeclaration<?> counterpart(TypeDeclaration<?> java,
            BodyDeclaration<?> jml) {
        String key = JmlCorrespondence.key(jml);
        if (key == null) {
            return null;
        }
        if (jml instanceof FieldDeclaration field) {
            // a Java field declaration may declare several fields (JLS 8.3)
            String name = field.getVariable(0).getNameAsString();
            return java.getFields().stream()
                    .filter(it -> it.getVariables().stream()
                            .anyMatch(variable -> variable.getNameAsString().equals(name)))
                    .findFirst().orElse(null);
        }
        for (BodyDeclaration<?> member : java.getMembers()) {
            if (key.equals(JmlCorrespondence.key(member))) {
                return member;
            }
        }
        return null;
    }

    /**
     * Moves the JML of a {@code .jml} declaration to its Java declaration: the JML modifiers of
     * the declaration and of its parameters or record components, and the names under which its
     * specification cases refer to the parameters. {@link #stripJml(Node)} has removed the JML of
     * the Java declaration. The Java declaration keeps its parameter names, which its body refers
     * to.
     * <p>
     * The parameters of a compact constructor are the record components (JLS 8.10.4.2), with
     * their JML. The parameters of the canonical constructor that the Java type declares in
     * compact form or implicitly are derived from its record components (JLS 8.10.4), which have
     * the JML of the record components of the {@code .jml} declaration; the JML of the
     * parameters of its {@code .jml} declaration is that JML.
     */
    private static void transferJml(BodyDeclaration<?> jml, BodyDeclaration<?> java,
            CompilationUnit jmlUnit, List<BuildingIssue> issues) {
        if (jml instanceof NodeWithModifiers<?> from && java instanceof NodeWithModifiers<?> to) {
            copyJmlModifiers(from, to, jmlUnit);
        }
        List<Parameter> from = parameters(jml);
        List<Parameter> to = parameters(java);
        if (from != null && to != null && from.size() == to.size()) {
            // only a record declares a constructor with parameters implicitly (JLS 8.10.4)
            boolean derived = java instanceof CompactConstructorDeclaration
                    || java instanceof ConstructorDeclaration
                            && java.containsData(JavaTransformer.IMPLICITLY_DECLARED);
            RecordDeclaration record = jml instanceof ConstructorDeclaration
                    && jml.getParentNode().orElse(null) instanceof RecordDeclaration it ? it : null;
            ImmutableList<String> names = ImmutableList.nil();
            for (int i = 0; i < from.size(); i++) {
                if (!derived) {
                    copyJmlModifiers(from.get(i), to.get(i), jmlUnit);
                } else if (record != null && !jmlWords(from.get(i))
                        .equals(jmlWords(record.getParameter(i)))) {
                    issues.add(issue(jmlUnit, from.get(i), "The JML of the parameter "
                        + from.get(i).getNameAsString() + " of the canonical constructor of "
                        + record.getNameAsString()
                        + " differs from the JML of its record component. The .java file declares"
                        + " the canonical constructor in compact form or implicitly, so its"
                        + " parameters are the record components (JLS 8.10.4, 8.10.4.2)."));
                }
                names = names.append(from.get(i).getNameAsString());
            }
            if (java instanceof CallableDeclaration<?>
                    || java instanceof CompactConstructorDeclaration) {
                java.setData(JMLTransformer.KEY_SPEC_PARAMETER_NAMES, names);
            }
        }
    }

    /**
     * Returns the words of the JML comments before the type of a parameter, sorted, such as
     * {@code nullable}.
     */
    private static List<String> jmlWords(Parameter parameter) {
        List<String> words = new ArrayList<>();
        for (Modifier modifier : parameter.getModifiers()) {
            if (modifier.getKeyword() instanceof JmlDocModifier comment) {
                for (JmlDoc text : comment.getJmlComments()) {
                    Matcher matcher = WORD.matcher(text.getContent());
                    while (matcher.find()) {
                        words.add(matcher.group());
                    }
                }
            }
        }
        Collections.sort(words);
        return words;
    }

    private static final Pattern WORD = Pattern.compile("[A-Za-z_][A-Za-z_0-9]*");

    private static void copyJmlModifiers(NodeWithModifiers<?> from, NodeWithModifiers<?> to,
            CompilationUnit jmlUnit) {
        for (Modifier modifier : from.getModifiers()) {
            if (JmlCorrespondence.isJmlModifier(modifier)) {
                to.getModifiers().add(fromJmlFile(modifier.clone(), jmlUnit));
            }
        }
    }

    /**
     * Inserts the JML comments of a {@code .jml} declaration before the given declaration of the
     * Java type, or at the end of its body for class-level specifications.
     */
    private static void insertDocs(TypeDeclaration<?> owner,
            @Nullable BodyDeclaration<?> before, List<BodyDeclaration<?>> docs,
            CompilationUnit jmlUnit) {
        var members = owner.getMembers();
        int index = before == null ? members.size() : members.indexOf(before);
        if (index < 0) {
            index = members.size();
        }
        for (BodyDeclaration<?> doc : docs) {
            members.add(index++, fromJmlFile(doc.clone(), jmlUnit));
        }
    }

    /**
     * Stores the {@code .jml} file under {@link JMLTransformer#KEY_SOURCE_FILE} at a node that is
     * moved or copied from the {@code .jml} file into the Java compilation unit. Errors in the JML
     * of the node are reported at that file.
     */
    private static <N extends Node> N fromJmlFile(N node, CompilationUnit jmlUnit) {
        jmlUnit.getStorage().ifPresent(
            storage -> node.setData(JMLTransformer.KEY_SOURCE_FILE, storage.getPath().toUri()));
        return node;
    }

    /**
     * Splits the field declarations of several variables of the {@code .jml} declaration of a
     * type that the Java declaration groups differently, such that each part corresponds to one
     * Java field declaration; a split declaration declares the same fields (JLS 8.3). Each part
     * keeps the variables of its {@code .jml} declaration under {@link #FIELD_GROUP}. The Java
     * declaration is not split: KeY's model of the program does not depend on the {@code .jml}
     * file.
     */
    private static void splitFields(TypeDeclaration<?> java, TypeDeclaration<?> jml) {
        Set<List<String>> javaGroups = new LinkedHashSet<>();
        java.getFields().forEach(it -> javaGroups.add(variables(it)));
        var jmlMembers = jml.getMembers();
        for (int index = jmlMembers.size() - 1; index >= 0; index--) {
            if (jmlMembers.get(index) instanceof FieldDeclaration field
                    && field.getVariables().size() > 1 && !javaGroups.contains(variables(field))) {
                split(jmlMembers, index);
            }
        }
    }

    private static List<String> variables(FieldDeclaration field) {
        return field.getVariables().stream().map(VariableDeclarator::getNameAsString).toList();
    }

    /** The variables of the {@code .jml} field declaration that a part of it was split from. */
    private static final DataKey<List<String>> FIELD_GROUP = new DataKey<>() {
    };

    /**
     * Returns the variables of a {@code .jml} field declaration, or of the declaration that it
     * was split from.
     */
    private static List<String> group(FieldDeclaration field) {
        return field.containsData(FIELD_GROUP) ? field.getData(FIELD_GROUP) : variables(field);
    }

    private static BuildingIssue regrouped(FieldDeclaration jml, FieldDeclaration java,
            CompilationUnit jmlUnit) {
        return issue(jmlUnit, jml, "The .jml file declares the fields "
            + String.join(", ", group(jml)) + " in one field declaration with JML modifiers, the"
            + " .java file declares " + String.join(", ", variables(java))
            + " in one field declaration. The JML modifiers of a field declaration apply to all"
            + " its fields; declare these fields as the .java file does.");
    }

    private static void split(NodeList<BodyDeclaration<?>> members, int index) {
        FieldDeclaration field = (FieldDeclaration) members.get(index);
        List<FieldDeclaration> split = new ArrayList<>(field.getVariables().size());
        for (VariableDeclarator variable : field.getVariables()) {
            FieldDeclaration single = field.clone();
            single.setVariables(new NodeList<>(variable.clone()));
            single.setData(FIELD_GROUP, variables(field));
            split.add(single);
        }
        members.remove(index);
        members.addAll(index, split);
    }

    private static BuildingIssue issue(CompilationUnit unit, Node node, String message) {
        Position position = node.getRange()
                .map(range -> Position.newOneBased(range.begin.line, range.begin.column))
                .orElse(UNDEFINED);
        return new BuildingIssue(message, null, false, position, source(unit));
    }

    private static boolean isJml(CompilationUnit unit) {
        return unit.getStorage()
                .map(storage -> storage.getPath().getFileName().toString()
                        .toLowerCase(Locale.ROOT).endsWith(".jml"))
                .orElse(false);
    }

    private static String source(CompilationUnit unit) {
        return unit.getStorage().map(storage -> storage.getPath().toString()).orElse("<unknown>");
    }

    /**
     * A Java declaration of a top-level type and the declaration of the type in its {@code .jml}
     * file.
     */
    private record Overlay(Declaration java, Declaration jml) {
    }

    private record Declaration(CompilationUnit unit, TypeDeclaration<?> declaration, boolean jml) {
    }
}
