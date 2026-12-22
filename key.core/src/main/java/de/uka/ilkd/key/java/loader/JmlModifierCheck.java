/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.speclang.jml.pretranslation.JMLModifier;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.util.parsing.Position;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.*;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.ast.jml.doc.JmlDocContainer;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import com.github.javaparser.ast.jml.doc.JmlDocType;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.nodeTypes.NodeWithParameters;
import com.github.javaparser.jml.JmlDocSanitizer;
import org.jspecify.annotations.Nullable;

/**
 * Rejects JML modifiers that would change a Java declaration. It reads the JML comments of a
 * compilation unit before they are translated:
 * <ul>
 * <li>a Java declaration is neither ghost nor model: ghost and model declarations are written
 * inside JML annotations (JML RM §3.5);</li>
 * <li>the Java modifiers {@code static}, {@code abstract}, {@code public}, {@code protected} and
 * {@code private} are written in Java (JML RM §17.2, Appendix A);</li>
 * <li>{@code instance} designates a non-static JML field (JML RM §9.1.7);</li>
 * <li>{@code final} in JML forbids the assignment of the field outside its initializers and
 * constructors (JML RM §9.1.1), which KeY does not check.</li>
 * </ul>
 */
public final class JmlModifierCheck {

    private static final Map<String, JMLModifier> MODIFIERS = Arrays.stream(JMLModifier.values())
            .collect(Collectors.toMap(JMLModifier::toString, Function.identity()));

    private final CompilationUnit unit;
    private final JmlDocSanitizer sanitizer = new JmlDocSanitizer(Set.copyOf(
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().getJmlEnabledKeys()));
    private final List<BuildingIssue> issues = new ArrayList<>();
    private final Map<JmlDoc, Node> origins = new IdentityHashMap<>();

    private JmlModifierCheck(CompilationUnit unit) {
        this.unit = unit;
    }

    /**
     * Checks the JML modifiers of the Java declarations of a compilation unit.
     *
     * @param unit a compilation unit with unprocessed JML comments
     * @throws BuildingExceptions if a JML modifier changes a Java declaration
     */
    public static void check(CompilationUnit unit) {
        var check = new JmlModifierCheck(unit);
        check.members(unit.getTypes());
        if (!check.issues.isEmpty()) {
            throw new BuildingExceptions(check.issues);
        }
    }

    /**
     * Checks the declarations of a type body or compilation unit. A JML comment that consists of
     * modifiers only belongs to the following declaration.
     */
    private void members(List<? extends BodyDeclaration<?>> members) {
        List<JmlDoc> pending = new ArrayList<>();
        for (BodyDeclaration<?> member : members) {
            if (member instanceof JmlDocContainer comment
                    && (member instanceof JmlDocDeclaration || member instanceof JmlDocType)) {
                comment.getJmlComments().forEach(doc -> {
                    pending.add(doc);
                    origins.put(doc, member);
                });
            } else {
                if (member instanceof FieldDeclaration field) {
                    fieldGroup(field, pending);
                }
                for (JmlDoc doc : pending) {
                    check(member, new NodeList<>(doc), doc, origins.get(doc));
                }
                pending.clear();
                declaration(member);
            }
        }
    }

    /**
     * The JML modifiers before a field declaration of a {@code .jml} file do not apply to a field
     * declaration of the Java file that declares other fields.
     */
    private void fieldGroup(FieldDeclaration field, List<JmlDoc> comments) {
        for (JmlDoc doc : comments) {
            Node container = origins.get(doc);
            if (container.containsData(JMLTransformer.KEY_FIELD_GROUP)
                    && !modifiers(new NodeList<>(doc)).isEmpty()) {
                issues.add(issue(doc, container, null,
                    "The JML modifiers before the .jml declaration of"
                        + " the fields "
                        + String.join(", ", container.getData(JMLTransformer.KEY_FIELD_GROUP))
                        + " would apply to the field declaration of the .java file, which declares "
                        + field.getVariables().stream().map(VariableDeclarator::getNameAsString)
                                .collect(Collectors.joining(", "))
                        + ". The JML modifiers of a field declaration apply to all its fields; declare"
                        + " these fields as the .java file does."));
            }
        }
    }

    private void declaration(BodyDeclaration<?> declaration) {
        if (declaration instanceof NodeWithModifiers<?> withModifiers) {
            modifiers(declaration, withModifiers);
        }
        if (declaration instanceof NodeWithParameters<?> withParameters) {
            withParameters.getParameters()
                    .forEach(parameter -> modifiers(parameter, parameter));
        }
        if (declaration instanceof TypeDeclaration<?> type) {
            members(type.getMembers());
        }
    }

    private void modifiers(Node declaration, NodeWithModifiers<?> withModifiers) {
        for (Modifier modifier : withModifiers.getModifiers()) {
            if (modifier.getKeyword() instanceof JmlDocModifier comment) {
                check(declaration, comment.getJmlComments(), modifier, modifier);
            }
        }
    }

    private void check(Node declaration, NodeList<JmlDoc> comment, Node location, Node container) {
        List<JMLModifier> modifiers = modifiers(comment);
        if (!(declaration instanceof NodeWithModifiers<?>) && !modifiers.isEmpty()) {
            issues.add(issue(location, container, null,
                "Modifiers before node that cannot have modifiers: " + modifiers.stream()
                        .map(JMLModifier::toString).collect(Collectors.joining(", "))
                    + "."));
            return;
        }
        for (JMLModifier modifier : modifiers) {
            String reason = switch (modifier) {
                case GHOST, MODEL -> "The JML modifier " + modifier + " is not allowed on the Java"
                    + " declaration of " + describe(declaration) + ". Ghost and model declarations"
                    + " are written inside JML annotations (JML RM §3.5).";
                case STATIC, ABSTRACT, PUBLIC, PROTECTED, PRIVATE -> "The Java modifier " + modifier
                    + " is not allowed in a JML annotation on the Java declaration of "
                    + describe(declaration) + ". A JML annotation does not change the Java"
                    + " modifiers of a declaration (JML RM §17.2).";
                case INSTANCE ->
                    "The JML modifier instance is not allowed on the Java declaration of "
                        + describe(declaration) + ". It designates a non-static JML field (JML RM"
                        + " §9.1.7).";
                case FINAL -> "The JML modifier final is not supported on the Java declaration of "
                    + describe(declaration) + ". KeY does not check that it is assigned only in"
                    + " initializers and constructors (JML RM §9.1.1).";
                default -> null;
            };
            if (reason != null) {
                issues.add(issue(location, container, modifier.toString(), reason));
            }
        }
    }

    /** Returns the modifiers of a comment that consists of JML modifiers only, else none. */
    private List<JMLModifier> modifiers(NodeList<JmlDoc> comment) {
        List<JMLModifier> result = new ArrayList<>();
        for (String word : sanitizer.asString(comment).split("[\\s;]+")) {
            if (!word.isEmpty()) {
                JMLModifier modifier = MODIFIERS.get(word);
                if (modifier == null) {
                    return List.of();
                }
                result.add(modifier);
            }
        }
        return result;
    }

    private BuildingIssue issue(Node location, Node container, @Nullable String word,
            String reason) {
        Position position = location.getRange()
                .map(range -> Position.newOneBased(range.begin.line, range.begin.column))
                .orElse(Position.UNDEFINED);
        if (word != null && location instanceof JmlDoc doc) {
            position = positionOf(word, doc, position);
        } else if (word != null && location instanceof Modifier modifier
                && modifier.getKeyword() instanceof JmlDocModifier comment) {
            for (JmlDoc doc : comment.getJmlComments()) {
                position = doc.getRange()
                        .map(range -> positionOf(word, doc,
                            Position.newOneBased(range.begin.line, range.begin.column)))
                        .orElse(position);
            }
        }
        String source = unit.getStorage().map(storage -> storage.getPath().toString())
                .orElse("<unknown>");
        for (Node node = container; node != null; node = node.getParentNode().orElse(null)) {
            if (node.containsData(JMLTransformer.KEY_SOURCE_FILE)) {
                source = Path.of(node.getData(JMLTransformer.KEY_SOURCE_FILE)).toString();
                break;
            }
        }
        return new BuildingIssue(reason, null, false, position, source);
    }

    /** The position of a word of a comment that starts at the given position. */
    private static Position positionOf(String word, JmlDoc comment, Position start) {
        String content = comment.getContent();
        var matcher = Pattern.compile("\\b" + word + "\\b").matcher(content);
        if (!matcher.find()) {
            return start;
        }
        String before = content.substring(0, matcher.start());
        int lineBreaks = (int) before.chars().filter(c -> c == '\n').count();
        int column = lineBreaks == 0 ? start.column() + before.length()
                : before.length() - before.lastIndexOf('\n');
        return Position.newOneBased(start.line() + lineBreaks, column);
    }

    private static String describe(Node declaration) {
        return switch (declaration) {
            case FieldDeclaration field -> "field " + field.getVariables().stream()
                    .map(VariableDeclarator::getNameAsString).collect(Collectors.joining(", "));
            case MethodDeclaration method -> "method " + method.getNameAsString();
            case ConstructorDeclaration constructor -> "constructor "
                + constructor.getNameAsString();
            case TypeDeclaration<?> type -> "type " + type.getNameAsString();
            case Parameter parameter -> "parameter " + parameter.getNameAsString();
            default -> declaration.getClass().getSimpleName();
        };
    }
}
