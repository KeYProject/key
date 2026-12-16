/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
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

import org.key_project.util.parsing.Position;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import com.github.javaparser.ast.nodeTypes.NodeWithAnnotations;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.nodeTypes.NodeWithOptionalBlockStmt;
import com.github.javaparser.ast.nodeTypes.NodeWithParameters;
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
 * declaration (JML Reference Manual, chapter 17): its members are merged into the Java
 * declaration by signature, Java method bodies and field initializers are kept. If a {@code .jml}
 * file exists for a class, it replaces all JML specifications of the {@code .java} file except JML
 * statements inside method bodies (JML RM §17.3); there is no merging of the files' contents.
 * Java parameter names are kept in the merged member and the specification is rewritten to refer
 * to them, so the copied Java body keeps its meaning.
 * <p>
 * A {@code .jml} declaration must correspond to a Java declaration, with the same Java modifiers
 * and annotations (JML RM §17.2); non-model declarations without a Java counterpart and
 * modifier/annotation differences are reported as errors. At most one {@code .jml} file per class
 * is allowed (JML RM §17.1).
 * <p>
 * If a type is only declared in a single JML file, that declaration is used as-is.
 */
public final class CompilationUnitMerger {

    private CompilationUnitMerger() {
    }

    /**
     * Merges the given compilation units and removes the declarations that are overlaid by a
     * JML file.
     *
     * @param units compilation units in classpath order
     * @return the units that still declare at least one type, in their original order
     * @throws BuildingExceptions if the units contain duplicate Java declarations, several JML
     *         files for one type, or an invalid JML overlay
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

        List<BuildingIssue> issues = new ArrayList<>();
        Set<TypeDeclaration<?>> removed = Collections.newSetFromMap(new IdentityHashMap<>());

        for (Map.Entry<String, List<Declaration>> entry : declarationsByName.entrySet()) {
            List<Declaration> declarations = entry.getValue();
            List<Declaration> javaDeclarations =
                declarations.stream().filter(it -> !it.jml).toList();
            List<Declaration> jmlDeclarations =
                declarations.stream().filter(it -> it.jml).toList();

            boolean hasError = false;
            if (javaDeclarations.size() > 1) {
                Declaration first = javaDeclarations.getFirst();
                for (Declaration duplicate : javaDeclarations.subList(1, javaDeclarations.size())) {
                    issues.add(duplicateJavaDeclaration(entry.getKey(), first, duplicate));
                }
                hasError = true;
            }
            if (jmlDeclarations.size() > 1) {
                Declaration first = jmlDeclarations.getFirst();
                for (Declaration duplicate : jmlDeclarations.subList(1, jmlDeclarations.size())) {
                    issues.add(duplicateJmlDeclaration(entry.getKey(), first, duplicate));
                }
                hasError = true;
            }
            if (hasError || declarations.size() < 2) {
                continue;
            }

            // One Java declaration and one JML overlay; the Java declaration is the base.
            Declaration base = javaDeclarations.getFirst();
            Declaration overlay = jmlDeclarations.getFirst();
            stripJavaSpecifications(base.declaration);
            mergeJml(base, overlay, issues);
            removed.add(overlay.declaration);
        }

        if (!issues.isEmpty()) {
            throw new BuildingExceptions(issues);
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

    private static BuildingIssue duplicateJmlDeclaration(String typeName, Declaration first,
            Declaration duplicate) {
        String message = "Class '" + typeName + "' has more than one JML specification file: '"
            + source(first.unit) + "' and '" + source(duplicate.unit)
            + "'. JML allows at most one .jml file per class.";
        return new BuildingIssue(message, null, false, UNDEFINED, source(duplicate.unit));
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
     * Drops all JML specifications of a Java declaration when a {@code .jml} overlay exists for the
     * type (JML RM §17.3). JML is stored either as {@link JmlDocDeclaration} members (class-level
     * and member-level comments) or as JML modifiers of a member. JML statements inside method
     * bodies are kept.
     */
    private static void stripJavaSpecifications(TypeDeclaration<?> type) {
        type.getMembers().removeIf(member -> member instanceof JmlDocDeclaration);
        for (BodyDeclaration<?> member : type.getMembers()) {
            if (member instanceof NodeWithModifiers<?> modifiers) {
                modifiers.getModifiers().removeIf(CompilationUnitMerger::isJmlModifier);
            }
            if (member instanceof CallableDeclaration<?> callable) {
                for (Parameter parameter : callable.getParameters()) {
                    parameter.getModifiers().removeIf(CompilationUnitMerger::isJmlModifier);
                }
            }
            if (member instanceof TypeDeclaration<?> nested) {
                stripJavaSpecifications(nested);
            }
        }
    }

    /**
     * Whether the modifier is a JML modifier rather than a Java modifier. JML comments inside a
     * declaration are represented as {@link JmlDocModifier}; expanded JML keywords use names
     * starting with {@code JML_}.
     */
    private static boolean isJmlModifier(Modifier modifier) {
        return !(modifier.getKeyword() instanceof Modifier.DefaultKeyword keyword)
                || keyword.name().startsWith("JML_");
    }

    /**
     * Merges a JML overlay into a type declaration, matching members by signature.
     */
    private static void mergeJml(Declaration base, Declaration overlay,
            List<BuildingIssue> issues) {
        TypeDeclaration<?> baseType = base.declaration;
        TypeDeclaration<?> overlayType = overlay.declaration;
        // keep the Java documentation, the overlay only supplies specifications
        if (baseType.getComment().isEmpty()) {
            overlayType.getComment().ifPresent(baseType::setComment);
        }
        flattenFields(baseType);
        flattenFields(overlayType);

        List<BodyDeclaration<?>> pendingDocs = new ArrayList<>();
        for (BodyDeclaration<?> member : overlayType.getMembers()) {
            if (member instanceof JmlDocDeclaration) {
                pendingDocs.add(member);
                continue;
            }

            BodyDeclaration<?> existing = findMember(baseType, member);
            if (existing == null) {
                if (isModelOrGhostDeclaration(member)) {
                    insertJmlDocs(baseType, null, pendingDocs);
                    baseType.addMember(member.clone());
                } else {
                    issues.add(missingJavaCounterpart(base, overlay, member));
                }
                pendingDocs.clear();
                continue;
            }
            mergeMember(baseType, existing, member, pendingDocs, overlay, issues);
            pendingDocs.clear();
        }
        // documents without a following member are class-level specifications
        insertJmlDocs(baseType, null, pendingDocs);
    }

    private static boolean isModelOrGhostDeclaration(BodyDeclaration<?> member) {
        if (!(member instanceof NodeWithModifiers<?> withModifiers)) {
            return false;
        }
        for (Modifier modifier : withModifiers.getModifiers()) {
            var keyword = modifier.getKeyword();
            if (keyword == Modifier.DefaultKeyword.JML_MODEL
                    || keyword == Modifier.DefaultKeyword.JML_GHOST) {
                return true;
            }
            if (keyword instanceof JmlDocModifier jmlModifier) {
                String text = jmlModifier.getJmlComments().toString();
                if (text.matches("(?s).*\\b(model|ghost)\\b.*")) {
                    return true;
                }
            }
        }
        return false;
    }

    private static BuildingIssue missingJavaCounterpart(Declaration base, Declaration overlay,
            BodyDeclaration<?> member) {
        String message = "JML declaration of " + describeMember(member) + " in '"
            + source(overlay.unit) + "' has no matching Java declaration in '"
            + source(base.unit)
            + "'. Only model declarations inside JML comments may be added by a .jml file.";
        return issue(overlay.unit, member, message);
    }

    private static String describeMember(BodyDeclaration<?> member) {
        if (member instanceof MethodDeclaration method) {
            return "method '" + method.getNameAsString() + "(" + parameterTypes(method) + ")'";
        }
        if (member instanceof ConstructorDeclaration constructor) {
            return "constructor '" + constructor.getNameAsString() + "("
                + parameterTypes(constructor) + ")'";
        }
        if (member instanceof FieldDeclaration field && !field.getVariables().isEmpty()) {
            return "field '" + field.getVariable(0).getNameAsString() + "'";
        }
        if (member instanceof TypeDeclaration<?> type) {
            return "type '" + type.getNameAsString() + "'";
        }
        return member.getClass().getSimpleName();
    }

    private static String parameterTypes(NodeWithParameters<?> member) {
        return member.getParameters().stream().map(it -> it.getType().asString())
                .collect(Collectors.joining(", "));
    }

    private static void mergeMember(TypeDeclaration<?> owner, BodyDeclaration<?> existing,
            BodyDeclaration<?> overlayMember, List<BodyDeclaration<?>> pendingDocs,
            Declaration overlay, List<BuildingIssue> issues) {
        if (existing instanceof TypeDeclaration<?> baseType
                && overlayMember instanceof TypeDeclaration<?> overlayType) {
            // nested types keep their Java members; only their specifications are overlaid
            insertJmlDocs(owner, existing, pendingDocs);
            checkJavaModifiersAndAnnotations(existing, overlayMember, overlay, issues);
            mergeJml(new Declaration(overlay.unit, baseType, false),
                new Declaration(overlay.unit, overlayType, true), issues);
            return;
        }

        // Keep the Java parameter names in the merged declaration and rewrite the JML
        // specification to refer to them. This leaves the copied Java body (including JML
        // statements in it) untouched and avoids changing the meaning of the body through a
        // shadowing parameter name.
        if (existing instanceof CallableDeclaration<?> javaCallable
                && overlayMember instanceof CallableDeclaration<?> jmlCallable) {
            Map<String, String> rename = new HashMap<>();
            int count = Math.min(javaCallable.getParameters().size(),
                jmlCallable.getParameters().size());
            for (int i = 0; i < count; i++) {
                String jmlName = jmlCallable.getParameter(i).getNameAsString();
                String javaName = javaCallable.getParameter(i).getNameAsString();
                if (!jmlName.equals(javaName)) {
                    rename.put(jmlName, javaName);
                    jmlCallable.getParameter(i).setName(javaName);
                }
            }
            renameIdentifiersInDocs(pendingDocs, rename);
        }

        BodyDeclaration<?> merged = overlayMember.clone();
        copyJavaContent(existing, merged);
        mergeModifiersAndAnnotations(existing, merged, overlay, issues);
        existing.replace(merged);
        insertJmlDocs(owner, merged, pendingDocs);
    }

    /**
     * Inserts the pending JML documents before the given member (or at the end of the type body
     * for class-level specifications).
     */
    private static void insertJmlDocs(TypeDeclaration<?> owner,
            @Nullable BodyDeclaration<?> before, List<BodyDeclaration<?>> docs) {
        if (docs.isEmpty()) {
            return;
        }
        var members = owner.getMembers();
        int index = before == null ? members.size() : members.indexOf(before);
        if (index < 0) {
            index = members.size();
        }
        for (BodyDeclaration<?> doc : docs) {
            members.add(index++, doc.clone());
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
            copyBody(javaMethod, jmlMethod);
            copyThrownExceptions(javaMethod, jmlMethod);
        } else if (javaMember instanceof ConstructorDeclaration javaConstructor
                && jmlMember instanceof ConstructorDeclaration jmlConstructor) {
            copyBody(javaConstructor, jmlConstructor);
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
            NodeWithOptionalBlockStmt<?> jmlDeclaration) {
        javaDeclaration.getBody().ifPresent(body -> jmlDeclaration.setBody(body.clone()));
    }

    private static void copyThrownExceptions(CallableDeclaration<?> javaDeclaration,
            CallableDeclaration<?> jmlDeclaration) {
        if (jmlDeclaration.getThrownExceptions().isEmpty()) {
            jmlDeclaration.setThrownExceptions(cloneAll(javaDeclaration.getThrownExceptions()));
        }
    }

    private static void renameIdentifiersInDocs(List<BodyDeclaration<?>> docs,
            Map<String, String> rename) {
        if (rename.isEmpty()) {
            return;
        }
        for (BodyDeclaration<?> doc : docs) {
            if (doc instanceof JmlDocDeclaration declaration) {
                NodeList<JmlDoc> comments = declaration.getJmlComments();
                for (int i = 0; i < comments.size(); i++) {
                    JmlDoc jmlDoc = comments.get(i);
                    String content = jmlDoc.getContent();
                    String renamed = renameIdentifiers(content, rename);
                    if (!renamed.equals(content)) {
                        // A fresh content-constructed doc has no stale token range that would
                        // make the JML transformer re-read the unrenamed original tokens.
                        comments.set(i, new JmlDoc(renamed));
                    }
                }
            }
        }
    }

    /**
     * Renames unqualified identifier references in JML comment text. String and character
     * literals are skipped; a token preceded by a dot (qualified name) or backslash (JML escape)
     * and a token followed by an opening parenthesis (method name) are not renamed.
     */
    private static String renameIdentifiers(String text, Map<String, String> rename) {
        StringBuilder result = new StringBuilder(text.length());
        int index = 0;
        int length = text.length();
        while (index < length) {
            char c = text.charAt(index);
            if (c == '"' || c == '\'') {
                int start = index;
                char quote = c;
                index++;
                while (index < length) {
                    char d = text.charAt(index++);
                    if (d == '\\' && index < length) {
                        index++;
                    } else if (d == quote) {
                        break;
                    }
                }
                result.append(text, start, index);
                continue;
            }
            if (Character.isJavaIdentifierStart(c)) {
                int start = index;
                index++;
                while (index < length && Character.isJavaIdentifierPart(text.charAt(index))) {
                    index++;
                }
                String identifier = text.substring(start, index);
                String replacement = rename.get(identifier);
                char previous = previousNonWhitespace(text, start);
                if (replacement != null && previous != '.' && previous != '\\'
                        && nextNonWhitespace(text, index) != '(') {
                    result.append(replacement);
                } else {
                    result.append(identifier);
                }
                continue;
            }
            result.append(c);
            index++;
        }
        return result.toString();
    }

    private static char previousNonWhitespace(String text, int index) {
        for (int i = index - 1; i >= 0; i--) {
            char c = text.charAt(i);
            if (!Character.isWhitespace(c)) {
                return c;
            }
        }
        return 0;
    }

    private static char nextNonWhitespace(String text, int index) {
        for (int i = index; i < text.length(); i++) {
            char c = text.charAt(i);
            if (!Character.isWhitespace(c)) {
                return c;
            }
        }
        return 0;
    }

    /**
     * The JML declaration must have the same Java modifiers and annotations as the Java
     * declaration; it may only add JML modifiers (JML RM §17.2).
     */
    private static void checkJavaModifiersAndAnnotations(BodyDeclaration<?> javaMember,
            BodyDeclaration<?> jmlMember, Declaration overlay, List<BuildingIssue> issues) {
        if (javaMember instanceof NodeWithModifiers<?> javaMods
                && jmlMember instanceof NodeWithModifiers<?> jmlMods) {
            Set<String> javaKeywords = javaModifierKeywords(javaMods);
            Set<String> jmlKeywords = javaModifierKeywords(jmlMods);
            if (!javaKeywords.equals(jmlKeywords)) {
                issues.add(issue(overlay.unit, jmlMember,
                    "The JML declaration of " + describeMember(jmlMember)
                        + " has different Java modifiers than its Java counterpart: Java has "
                        + javaKeywords + ", JML has " + jmlKeywords + "."));
            }
        }
        if (javaMember instanceof NodeWithAnnotations<?> javaAnnotations
                && jmlMember instanceof NodeWithAnnotations<?> jmlAnnotations) {
            Set<String> javaAnns = javaAnnotations.getAnnotations().stream()
                    .map(Object::toString).collect(Collectors.toSet());
            Set<String> jmlAnns = jmlAnnotations.getAnnotations().stream()
                    .map(Object::toString).collect(Collectors.toSet());
            if (!javaAnns.equals(jmlAnns)) {
                issues.add(issue(overlay.unit, jmlMember,
                    "The JML declaration of " + describeMember(jmlMember)
                        + " has different Java annotations than its Java counterpart: Java has "
                        + javaAnns + ", JML has " + jmlAnns + "."));
            }
        }
    }

    private static Set<String> javaModifierKeywords(NodeWithModifiers<?> declaration) {
        Set<String> result = new HashSet<>();
        for (Modifier modifier : declaration.getModifiers()) {
            if (!isJmlModifier(modifier)) {
                result.add(modifier.getKeyword().name());
            }
        }
        return result;
    }

    /**
     * Combines the merged Java declaration with the JML modifiers of the overlay (for example
     * {@code nullable} or {@code spec_public}); the Java modifiers are taken from the Java
     * declaration.
     */
    private static void mergeModifiersAndAnnotations(BodyDeclaration<?> javaMember,
            BodyDeclaration<?> jmlMember, Declaration overlay, List<BuildingIssue> issues) {
        checkJavaModifiersAndAnnotations(javaMember, jmlMember, overlay, issues);
        if (javaMember instanceof NodeWithModifiers<?> javaMods
                && jmlMember instanceof NodeWithModifiers<?> jmlMods) {
            NodeList<Modifier> merged = new NodeList<>();
            for (Modifier modifier : javaMods.getModifiers()) {
                if (!isJmlModifier(modifier)) {
                    merged.add(modifier.clone());
                }
            }
            for (Modifier modifier : jmlMods.getModifiers()) {
                if (isJmlModifier(modifier)) {
                    merged.add(modifier.clone());
                }
            }
            jmlMods.setModifiers(merged);
        }
        if (javaMember instanceof NodeWithAnnotations<?> javaAnnotations
                && jmlMember instanceof NodeWithAnnotations<?> jmlAnnotations) {
            // validated above to be equal; keep the Java annotation nodes
            NodeList<AnnotationExpr> merged = new NodeList<>();
            for (AnnotationExpr annotation : javaAnnotations.getAnnotations()) {
                merged.add(annotation.clone());
            }
            jmlAnnotations.setAnnotations(merged);
        }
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
                    && sameParameters(leftMethod, rightMethod)
                    && sameType(leftMethod.getType(), rightMethod.getType());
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
