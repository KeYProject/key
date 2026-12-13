/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.nodeTypes.NodeWithAnnotations;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.nodeTypes.NodeWithOptionalBlockStmt;
import com.github.javaparser.ast.nodeTypes.NodeWithParameters;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import org.jspecify.annotations.Nullable;

import static org.key_project.util.parsing.Position.UNDEFINED;

/**
 * Resolves clashes between compilation units that declare the same top-level type.
 * <p>
 * A type may be declared only once in Java source code. If two Java units declare the same type,
 * the load is aborted with a {@link BuildingExceptions} that names both files: silently picking
 * one of two implementations would verify the wrong code.
 * <p>
 * A {@code .jml} file is not a second declaration but a specification overlay on the Java
 * declaration: its members are merged into the Java declaration by signature, Java method bodies
 * and field initializers are kept. If several JML files target the same type, the last one wins
 * for a member specified more than once. Class-level specifications (invariants, represents
 * clauses, ...) are never replaced, so a Java file's own invariants always survive.
 * <p>
 * If a type is only declared in JML files, the first JML declaration is used as the base and later
 * JML declarations overlay it.
 */
public final class CompilationUnitMerger {

    private CompilationUnitMerger() {
    }

    /**
     * Merges the given compilation units and removes the declarations that are overlaid by a
     * later unit.
     *
     * @param units compilation units in classpath order
     * @return the units that still declare at least one type, in their original order
     * @throws BuildingExceptions if two Java units declare the same type
     */
    public static List<CompilationUnit> merge(List<CompilationUnit> units) {
        if (units.size() < 2) {
            return units;
        }

        Map<String, List<Declaration>> declarationsByName = new LinkedHashMap<>();
        for (CompilationUnit unit : units) {
            boolean jml = isJml(unit);
            for (TypeDeclaration<?> declaration : unit.getTypes()) {
                declaration.getFullyQualifiedName().ifPresent(name -> declarationsByName
                        .computeIfAbsent(name, ignored -> new ArrayList<>())
                        .add(new Declaration(unit, declaration, jml)));
            }
        }

        List<BuildingIssue> duplicateJavaDeclarations = new ArrayList<>();
        // JML documents that were inserted by this merger; only these may be replaced again.
        Set<BodyDeclaration<?>> overlayDocs = Collections.newSetFromMap(new IdentityHashMap<>());
        Set<TypeDeclaration<?>> removed = Collections.newSetFromMap(new IdentityHashMap<>());

        for (Map.Entry<String, List<Declaration>> entry : declarationsByName.entrySet()) {
            List<Declaration> declarations = entry.getValue();
            List<Declaration> javaDeclarations =
                declarations.stream().filter(it -> !it.jml).toList();
            if (javaDeclarations.size() > 1) {
                Declaration first = javaDeclarations.getFirst();
                for (Declaration duplicate : javaDeclarations.subList(1, javaDeclarations.size())) {
                    duplicateJavaDeclarations
                            .add(duplicateJavaDeclaration(entry.getKey(), first, duplicate));
                }
                continue;
            }
            if (declarations.size() < 2) {
                continue;
            }

            Declaration base = javaDeclarations.isEmpty() ? declarations.getFirst()
                    : javaDeclarations.getFirst();
            for (Declaration duplicate : declarations) {
                if (duplicate == base) {
                    continue;
                }
                mergeJml(base.declaration, duplicate.declaration, overlayDocs);
                removed.add(duplicate.declaration);
            }
        }

        if (!duplicateJavaDeclarations.isEmpty()) {
            throw new BuildingExceptions(duplicateJavaDeclarations);
        }

        if (removed.isEmpty()) {
            return units;
        }

        List<CompilationUnit> result = new ArrayList<>(units.size());
        for (CompilationUnit unit : units) {
            unit.getTypes().removeIf(removed::contains);
            if (!unit.getTypes().isEmpty()) {
                result.add(unit);
            }
        }
        return result;
    }

    private static BuildingIssue duplicateJavaDeclaration(String typeName, Declaration first,
            Declaration duplicate) {
        String message = "Duplicate class '" + typeName + "' is declared in '" + source(first.unit)
            + "' and in '" + source(duplicate.unit) + "'. Java sources must declare every"
            + " class exactly once.";
        return new BuildingIssue(message, null, false, UNDEFINED, source(duplicate.unit));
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
     * Merges a JML overlay into a type declaration, matching members by signature.
     */
    private static void mergeJml(TypeDeclaration<?> base, TypeDeclaration<?> overlay,
            Set<BodyDeclaration<?>> overlayDocs) {
        // keep the Java documentation, the overlay only supplies specifications
        if (base.getComment().isEmpty()) {
            overlay.getComment().ifPresent(base::setComment);
        }
        flattenFields(base);
        flattenFields(overlay);

        List<BodyDeclaration<?>> pendingDocs = new ArrayList<>();
        for (BodyDeclaration<?> member : overlay.getMembers()) {
            if (member instanceof JmlDocDeclaration) {
                pendingDocs.add(member);
                continue;
            }

            BodyDeclaration<?> existing = findMember(base, member);
            if (existing == null) {
                insertJmlDocs(base, null, pendingDocs, overlayDocs);
                base.addMember(member.clone());
            } else {
                mergeMember(base, existing, member, pendingDocs, overlayDocs);
            }
            pendingDocs.clear();
        }
        // documents without a following member are class-level specifications
        insertJmlDocs(base, null, pendingDocs, overlayDocs);
    }

    private static void mergeMember(TypeDeclaration<?> owner, BodyDeclaration<?> existing,
            BodyDeclaration<?> overlayMember, List<BodyDeclaration<?>> pendingDocs,
            Set<BodyDeclaration<?>> overlayDocs) {
        if (existing instanceof TypeDeclaration<?> baseType
                && overlayMember instanceof TypeDeclaration<?> overlayType) {
            // nested types keep their Java members; only their specifications are overlaid
            insertJmlDocs(owner, existing, pendingDocs, overlayDocs);
            mergeJml(baseType, overlayType, overlayDocs);
            return;
        }

        BodyDeclaration<?> merged = overlayMember.clone();
        copyJavaContent(existing, merged);
        keepJavaModifiers(existing, merged);
        existing.replace(merged);
        insertJmlDocs(owner, merged, pendingDocs, overlayDocs);
    }

    /**
     * Inserts the pending JML documents before the given member (or at the end of the type body
     * for class-level specifications). Documents inserted by an earlier JML file for the same
     * member are replaced, so that the last JML file wins; documents from the Java file are kept.
     */
    private static void insertJmlDocs(TypeDeclaration<?> owner, @Nullable BodyDeclaration<?> before,
            List<BodyDeclaration<?>> docs, Set<BodyDeclaration<?>> overlayDocs) {
        if (docs.isEmpty()) {
            return;
        }
        var members = owner.getMembers();
        int index = before == null ? members.size() : members.indexOf(before);
        if (before != null) {
            while (index > 0 && overlayDocs.contains(members.get(index - 1))) {
                members.remove(index - 1);
                index--;
            }
        }
        for (BodyDeclaration<?> doc : docs) {
            BodyDeclaration<?> clone = doc.clone();
            members.add(index++, clone);
            overlayDocs.add(clone);
        }
    }

    /**
     * Keeps the Java body or initializer of the current declaration when replacing it with a JML
     * overlay.
     */
    private static void copyJavaContent(BodyDeclaration<?> javaMember,
            BodyDeclaration<?> jmlMember) {
        if (javaMember instanceof MethodDeclaration javaMethod
                && jmlMember instanceof MethodDeclaration jmlMethod) {
            copyBody(javaMethod, jmlMethod, javaMethod.getParameters(),
                jmlMethod.getParameters());
            copyThrownExceptions(javaMethod, jmlMethod);
        } else if (javaMember instanceof ConstructorDeclaration javaConstructor
                && jmlMember instanceof ConstructorDeclaration jmlConstructor) {
            copyBody(javaConstructor, jmlConstructor, javaConstructor.getParameters(),
                jmlConstructor.getParameters());
            copyThrownExceptions(javaConstructor, jmlConstructor);
        } else if (javaMember instanceof FieldDeclaration javaField
                && jmlMember instanceof FieldDeclaration jmlField) {
            for (VariableDeclarator jmlVariable : jmlField.getVariables()) {
                javaField.getVariables().stream()
                        .filter(it -> it.getNameAsString().equals(jmlVariable.getNameAsString()))
                        .findFirst()
                        .flatMap(VariableDeclarator::getInitializer)
                        .ifPresent(it -> jmlVariable.setInitializer(it.clone()));
            }
        }
    }

    private static void copyBody(NodeWithOptionalBlockStmt<?> javaDeclaration,
            NodeWithOptionalBlockStmt<?> jmlDeclaration, NodeList<Parameter> javaParameters,
            NodeList<Parameter> jmlParameters) {
        javaDeclaration.getBody().ifPresent(body -> {
            BlockStmt copy = body.clone();
            renameParameters(copy, javaParameters, jmlParameters);
            jmlDeclaration.setBody(copy);
        });
    }

    private static void copyThrownExceptions(CallableDeclaration<?> javaDeclaration,
            CallableDeclaration<?> jmlDeclaration) {
        if (jmlDeclaration.getThrownExceptions().isEmpty()) {
            jmlDeclaration.setThrownExceptions(cloneAll(javaDeclaration.getThrownExceptions()));
        }
    }

    /**
     * A JML overlay may use different parameter names than the Java declaration. The Java body is
     * copied over, so its references to the parameters have to be renamed accordingly.
     */
    private static void renameParameters(BlockStmt body, NodeList<Parameter> javaParameters,
            NodeList<Parameter> jmlParameters) {
        int count = Math.min(javaParameters.size(), jmlParameters.size());
        String[] temporaryNames = new String[count];
        for (int i = 0; i < count; i++) {
            String javaName = javaParameters.get(i).getNameAsString();
            String jmlName = jmlParameters.get(i).getNameAsString();
            if (!javaName.equals(jmlName)) {
                // a unique intermediate name avoids clashes when names are swapped
                temporaryNames[i] = "$key$parameter$" + i;
                renameReferences(body, javaName, temporaryNames[i]);
            }
        }
        for (int i = 0; i < count; i++) {
            if (temporaryNames[i] != null) {
                renameReferences(body, temporaryNames[i],
                    jmlParameters.get(i).getNameAsString());
            }
        }
    }

    private static void renameReferences(BlockStmt body, String from, String to) {
        for (NameExpr name : body.findAll(NameExpr.class)) {
            if (name.getNameAsString().equals(from)) {
                name.setName(to);
            }
        }
    }

    /**
     * The Java declaration carries code-level modifiers (for example {@code final} or
     * {@code static}) that a JML overlay usually does not repeat. Conversely, the overlay may add
     * JML-only modifiers such as {@code nullable} or {@code spec_public}.
     */
    private static void keepJavaModifiers(BodyDeclaration<?> javaMember,
            BodyDeclaration<?> jmlMember) {
        if (javaMember instanceof NodeWithModifiers<?> javaMods
                && jmlMember instanceof NodeWithModifiers<?> jmlMods) {
            // the Java declaration determines visibility and code-level modifiers; the overlay
            // contributes the JML-only modifiers it adds (nullable, spec_public, model, ...)
            boolean javaVisibility = javaMods.getModifiers().stream()
                    .anyMatch(it -> modifierCategory(it).equals("visibility"));
            NodeList<Modifier> merged = new NodeList<>();
            Set<String> categories = new HashSet<>();
            for (Modifier modifier : jmlMods.getModifiers()) {
                String category = modifierCategory(modifier);
                if (category.equals("visibility") && javaVisibility) {
                    continue;
                }
                if (category.equals("jml") || categories.add(category)) {
                    merged.add(modifier.clone());
                }
            }
            for (Modifier modifier : javaMods.getModifiers()) {
                if (categories.add(modifierCategory(modifier))) {
                    merged.add(modifier.clone());
                }
            }
            jmlMods.setModifiers(merged);
        }
        if (javaMember instanceof NodeWithAnnotations<?> javaAnnotations
                && jmlMember instanceof NodeWithAnnotations<?> jmlAnnotations) {
            Set<String> present = jmlAnnotations.getAnnotations().stream().map(Object::toString)
                    .collect(Collectors.toSet());
            for (AnnotationExpr annotation : javaAnnotations.getAnnotations()) {
                if (present.add(annotation.toString())) {
                    jmlAnnotations.getAnnotations().add(annotation.clone());
                }
            }
        }
    }

    /**
     * Groups modifiers that exclude each other, such as the four visibility modifiers. Raw JML
     * modifiers are kept in their own category because they are specifications, not Java
     * modifiers.
     */
    private static String modifierCategory(Modifier modifier) {
        String name = modifier.getKeyword().name();
        if (name.startsWith("[[")) {
            return "jml";
        }
        return switch (name) {
            case "PUBLIC", "PROTECTED", "PRIVATE", "PACKAGE" -> "visibility";
            default -> name;
        };
    }

    /**
     * Splits {@code int a, b;} into one declaration per variable so that fields are matched by
     * name. The Java model treats the variables as separate fields anyway.
     */
    private static void flattenFields(TypeDeclaration<?> type) {
        var members = type.getMembers();
        for (int index = members.size() - 1; index >= 0; index--) {
            if (!(members.get(index) instanceof FieldDeclaration field)
                    || field.getVariables().size() < 2) {
                continue;
            }
            List<FieldDeclaration> split = new ArrayList<>(field.getVariables().size());
            for (VariableDeclarator variable : field.getVariables()) {
                split.add(new FieldDeclaration(cloneAll(field.getModifiers()),
                    cloneAll(field.getAnnotations()), new NodeList<>(variable.clone())));
            }
            members.remove(index);
            members.addAll(index, split);
        }
    }

    private static @Nullable BodyDeclaration<?> findMember(TypeDeclaration<?> base,
            BodyDeclaration<?> member) {
        for (BodyDeclaration<?> candidate : base.getMembers()) {
            if (sameDeclaration(candidate, member)) {
                return candidate;
            }
        }
        return null;
    }

    private static boolean sameDeclaration(BodyDeclaration<?> left, BodyDeclaration<?> right) {
        if (left instanceof MethodDeclaration leftMethod
                && right instanceof MethodDeclaration rightMethod) {
            return leftMethod.getNameAsString().equals(rightMethod.getNameAsString())
                    && sameParameters(leftMethod, rightMethod);
        }
        if (left instanceof ConstructorDeclaration leftConstructor
                && right instanceof ConstructorDeclaration rightConstructor) {
            return sameParameters(leftConstructor, rightConstructor);
        }
        if (left instanceof FieldDeclaration leftField
                && right instanceof FieldDeclaration rightField) {
            return leftField.getVariables().size() == 1 && rightField.getVariables().size() == 1
                    && leftField.getVariable(0).getNameAsString()
                            .equals(rightField.getVariable(0).getNameAsString());
        }
        if (left instanceof TypeDeclaration<?> leftType
                && right instanceof TypeDeclaration<?> rightType) {
            return leftType.getNameAsString().equals(rightType.getNameAsString());
        }
        if (left instanceof EnumConstantDeclaration leftConstant
                && right instanceof EnumConstantDeclaration rightConstant) {
            return leftConstant.getNameAsString().equals(rightConstant.getNameAsString());
        }
        if (left instanceof AnnotationMemberDeclaration leftMember
                && right instanceof AnnotationMemberDeclaration rightMember) {
            return leftMember.getNameAsString().equals(rightMember.getNameAsString());
        }
        return left instanceof CompactConstructorDeclaration
                && right instanceof CompactConstructorDeclaration;
    }

    private static boolean sameParameters(NodeWithParameters<?> left,
            NodeWithParameters<?> right) {
        if (left.getParameters().size() != right.getParameters().size()) {
            return false;
        }
        for (int i = 0; i < left.getParameters().size(); i++) {
            if (!sameParameterType(left.getParameters().get(i), right.getParameters().get(i))) {
                return false;
            }
        }
        return true;
    }

    /**
     * Compares parameter types as they are written in source code: a varargs parameter is
     * compared as its array type, and scoping is only taken into account when both types are
     * qualified, so that {@code java.lang.String} matches {@code String}.
     */
    private static boolean sameParameterType(Parameter left, Parameter right) {
        if (left.isVarArgs() == right.isVarArgs()) {
            return sameType(left.getType(), right.getType());
        }
        Parameter varArgs = left.isVarArgs() ? left : right;
        Parameter array = left.isVarArgs() ? right : left;
        return array.getType() instanceof ArrayType arrayType
                && sameType(varArgs.getType(), arrayType.getComponentType());
    }

    private static boolean sameType(Type left, Type right) {
        if (left instanceof ArrayType leftArray && right instanceof ArrayType rightArray) {
            return sameType(leftArray.getComponentType(), rightArray.getComponentType());
        }
        if (left instanceof ClassOrInterfaceType leftClass
                && right instanceof ClassOrInterfaceType rightClass) {
            if (!leftClass.getNameAsString().equals(rightClass.getNameAsString())) {
                return false;
            }
            if (leftClass.getScope().isPresent() && rightClass.getScope().isPresent()) {
                return normalize(leftClass.getScope().get().asString())
                        .equals(normalize(rightClass.getScope().get().asString()));
            }
            return true;
        }
        return normalize(left.asString()).equals(normalize(right.asString()));
    }

    private static String normalize(String type) {
        return type.replaceAll("\\s+", "");
    }

    @SuppressWarnings("unchecked")
    private static <T extends Node> NodeList<T> cloneAll(List<T> nodes) {
        NodeList<T> clone = new NodeList<>();
        for (T node : nodes) {
            clone.add((T) node.clone());
        }
        return clone;
    }

    private record Declaration(CompilationUnit unit, TypeDeclaration<?> declaration, boolean jml) {
    }
}
