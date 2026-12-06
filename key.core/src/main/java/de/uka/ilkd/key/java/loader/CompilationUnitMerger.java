/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.AnnotationMemberDeclaration;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.CompactConstructorDeclaration;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.EnumConstantDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Resolves clashes between compilation units that declare the same top-level type.
 * <p>
 * Java files follow the classpath rule: the first declaration wins and every later declaration is
 * reported as a warning and ignored. A {@code .jml} file is treated as a specification overlay on
 * the Java declaration: its members are merged into the first Java declaration, keeping Java method
 * bodies. If several JML files target the same type, the last one's JML wins.
 * <p>
 * If a type is only declared in JML files, the first JML declaration is used as the base and later
 * JML declarations overlay it.
 */
public final class CompilationUnitMerger {
    private static final Logger LOGGER = LoggerFactory.getLogger(CompilationUnitMerger.class);

    private CompilationUnitMerger() {
    }

    /**
     * Removes duplicate top-level declarations from the given units and merges JML overlays into
     * their Java base declaration.
     *
     * @param units compilation units in classpath order
     * @return the units that still declare at least one type, in their original order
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

        Set<TypeDeclaration<?>> removed = Collections
                .newSetFromMap(new IdentityHashMap<>());
        for (Map.Entry<String, List<Declaration>> entry : declarationsByName.entrySet()) {
            List<Declaration> declarations = entry.getValue();
            if (declarations.size() < 2) {
                continue;
            }

            Declaration base = declarations.stream()
                    .filter(it -> !it.jml)
                    .findFirst()
                    .orElse(declarations.getFirst());
            for (Declaration duplicate : declarations) {
                if (duplicate == base) {
                    continue;
                }
                if (duplicate.jml) {
                    mergeJml(base.declaration, duplicate.declaration);
                } else {
                    LOGGER.warn(
                        "Duplicate class '{}': keeping '{}' (loaded first) and ignoring '{}'.",
                        entry.getKey(), source(base.unit), source(duplicate.unit));
                }
                removed.add(duplicate.declaration);
            }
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

    private static boolean isJml(CompilationUnit unit) {
        return unit.getStorage()
                .map(storage -> storage.getPath().getFileName().toString()
                        .toLowerCase(Locale.ROOT).endsWith(".jml"))
                .orElse(false);
    }

    private static String source(CompilationUnit unit) {
        return unit.getStorage().map(storage -> storage.getPath().toString()).orElse("<unknown>");
    }

    private static void mergeJml(TypeDeclaration<?> base, TypeDeclaration<?> overlay) {
        overlay.getComment().ifPresent(base::setComment);
        List<BodyDeclaration<?>> pendingDocs = new ArrayList<>();
        for (BodyDeclaration<?> member : overlay.getMembers()) {
            if (member instanceof JmlDocDeclaration) {
                pendingDocs.add(member);
                continue;
            }

            BodyDeclaration<?> existing = findMember(base, member);
            if (existing == null) {
                for (BodyDeclaration<?> doc : pendingDocs) {
                    base.addMember(doc.clone());
                }
                base.addMember(member.clone());
            } else if (!pendingDocs.isEmpty()) {
                removePrecedingJmlDoc(base, existing);
                insertJmlDocsBefore(base, existing, pendingDocs);
                BodyDeclaration<?> merged = member.clone();
                copyJavaContent(existing, merged);
                existing.replace(merged);
            }
            // Without a JML declaration for this member, keep the base member and its earlier JML.
            pendingDocs.clear();
        }
        for (BodyDeclaration<?> doc : pendingDocs) {
            base.addMember(doc.clone());
        }
    }

    private static void removePrecedingJmlDoc(TypeDeclaration<?> base,
            BodyDeclaration<?> member) {
        var members = base.getMembers();
        int index = members.indexOf(member);
        if (index > 0 && members.get(index - 1) instanceof JmlDocDeclaration) {
            members.remove(index - 1);
        }
    }

    private static void insertJmlDocsBefore(TypeDeclaration<?> base, BodyDeclaration<?> member,
            List<BodyDeclaration<?>> docs) {
        var members = base.getMembers();
        int index = members.indexOf(member);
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
            javaMethod.getBody().ifPresent(body -> jmlMethod.setBody(body.clone()));
        } else if (javaMember instanceof ConstructorDeclaration javaConstructor
                && jmlMember instanceof ConstructorDeclaration jmlConstructor) {
            javaConstructor.getBody()
                    .ifPresent(body -> jmlConstructor.setBody(body.clone()));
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

    private static @Nullable BodyDeclaration<?> findMember(TypeDeclaration<?> base,
            BodyDeclaration<?> member) {
        String key = memberKey(member);
        if (key == null) {
            return null;
        }
        for (BodyDeclaration<?> candidate : base.getMembers()) {
            if (key.equals(memberKey(candidate))) {
                return candidate;
            }
        }
        return null;
    }

    private static @Nullable String memberKey(BodyDeclaration<?> member) {
        if (member instanceof MethodDeclaration method) {
            return "M:" + method.getNameAsString() + parameters(method);
        }
        if (member instanceof ConstructorDeclaration constructor) {
            return "C:" + parameters(constructor);
        }
        if (member instanceof FieldDeclaration field) {
            StringBuilder key = new StringBuilder("F:");
            field.getVariables().forEach(it -> key.append(it.getNameAsString()).append(','));
            return key.toString();
        }
        if (member instanceof TypeDeclaration<?> type) {
            return "T:" + type.getNameAsString();
        }
        if (member instanceof EnumConstantDeclaration constant) {
            return "E:" + constant.getNameAsString();
        }
        if (member instanceof AnnotationMemberDeclaration annotationMember) {
            return "A:" + annotationMember.getNameAsString();
        }
        if (member instanceof CompactConstructorDeclaration) {
            return "CC";
        }
        return null;
    }

    private static String parameters(
            com.github.javaparser.ast.nodeTypes.NodeWithParameters<?> declaration) {
        StringBuilder parameters = new StringBuilder("(");
        declaration.getParameters().forEach(it -> parameters.append(it.getType()).append(','));
        return parameters.append(')').toString();
    }

    private record Declaration(CompilationUnit unit, TypeDeclaration<?> declaration, boolean jml) {
    }
}
