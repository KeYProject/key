/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline.lambda;

import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.function.UnaryOperator;

import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.ast.jml.doc.JmlDocStmt;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.jspecify.annotations.Nullable;

/**
 * The (explicit) JML contract of a lambda expression or of a method reference, in the form of
 * the specification clauses written inside the lambda's block body (Csiky, Def. 6):
 * <pre>
 * (x) -&gt; {
 *     //@ requires pre;
 *     //@ ensures post;
 *     //@ invariant inv;
 *     //@ assignable footprint;
 *     //@ accessible acc;
 *     ...
 * }
 * </pre>
 * <p>
 * The clauses are extracted by the {@link LambdaReplacer} (as leading {@link JmlDocStmt}
 * statements of the block body), stored on the generated class declaration via the {@link #KEY}
 * data key, and later turned into JML model methods (and {@code represents} clauses) by the
 * {@code LambdaContractModelMethods} pipeline step — the "contract conversion" of Csiky's
 * thesis, Def. 7/8.
 * <p>
 * This class is the textual representation passed between those two pipeline stages; the
 * conversion into JML model declarations itself is implemented in {@code
 * LambdaContractModelMethods}, driven by the {@link ClauseKind} mapping. The class also provides
 * the identifier tokenizer ({@link #parts}) used to rewrite clause bodies ({@code cb}).
 * <p>
 * Only clause kinds that {@link ClauseKind} knows about are captured; every other JML comment
 * inside a lambda body is left untouched.
 *
 * @author weigl
 */
public final class LambdaContractSpec {

    /** Data key under which the contract is attached to the generated (local) class. */
    public static final DataKey<LambdaContractSpec> KEY = new DataKey<>() {
    };

    /**
     * The specification clause kinds of a lambda contract, mapping to the model methods of
     * Table 6.1 of the thesis.
     */
    public enum ClauseKind {
        REQUIRES, ENSURES, INVARIANT, ASSIGNABLE, ACCESSIBLE;

        /**
         * The model method a clause of this kind is converted into (Table 6.1). Every clause
         * kind has a model method; the frame clauses can alternatively be stated as model
         * fields, see {@link #modelFieldName()}.
         */
        public String modelMethodName() {
            return switch (this) {
                case REQUIRES -> "preCondition";
                case ENSURES -> "postCondition";
                case INVARIANT -> "invariantMethod";
                case ASSIGNABLE -> "frameCondition";
                case ACCESSIBLE -> "accessibleMethod";
            };
        }

        /**
         * The model field a frame clause can alternatively be converted into; {@code null} for
         * the predicate clauses.
         */
        public @Nullable String modelFieldName() {
            return switch (this) {
                case ASSIGNABLE -> "footprint";
                case ACCESSIBLE -> "accessibleFields";
                default -> null;
            };
        }

        /**
         * Whether the generated model method additionally gets a parameter {@code __result}
         * holding the result of the functional method (Def. 7: postCondition and
         * invariantMethod).
         */
        public boolean takesResult() {
            return this == ENSURES || this == INVARIANT;
        }

        static @Nullable ClauseKind fromKeyword(String keyword) {
            return switch (keyword.toLowerCase(Locale.ROOT)) {
                case "requires" -> REQUIRES;
                case "ensures" -> ENSURES;
                case "invariant" -> INVARIANT;
                case "assignable", "modifies" -> ASSIGNABLE;
                case "accessible" -> ACCESSIBLE;
                default -> null;
            };
        }
    }

    /** A single specification clause: its kind and the raw JML expression text. */
    public record Clause(ClauseKind kind, String expression) {
    }

    private final List<Clause> clauses = new ArrayList<>();

    public void add(Clause clause) {
        clauses.add(clause);
    }

    public void addAll(LambdaContractSpec other) {
        if (other != null) {
            clauses.addAll(other.clauses);
        }
    }

    public List<Clause> clauses() {
        return clauses;
    }

    /**
     * Returns whether the given block body starts with JML contract clauses that are immediately
     * followed by a nested block statement. Such a body is ambiguous: the leading JML comment
     * could be read either as the lambda's contract or as a specification of the nested block
     * (see Csiky, Def. 6), so the syntax is rejected by the {@link LambdaReplacer}.
     *
     * @param block the block body of a lambda expression
     * @return {@code true} if leading JML contract clauses are followed by a block statement
     */
    public static boolean hasContractBeforeNestedBlock(BlockStmt block) {
        List<JmlDoc> docs = new ArrayList<>();
        for (Statement stmt : block.getStatements()) {
            if (stmt instanceof JmlDocStmt jml) {
                docs.addAll(jml.getJmlComments());
                continue;
            }
            return stmt instanceof BlockStmt && fromJmlDocs(docs) != null;
        }
        return false;
    }

    /**
     * Extracts the leading contract clauses of the given block body and (optionally) removes
     * the consumed {@link JmlDocStmt} statements from the block.
     *
     * @param block the block body of a lambda expression or of the target method of a method
     *        reference
     * @param remove whether to remove the consumed JML statements from {@code block} (safe only
     *        for cloned bodies, e.g. the SAM method body of a generated class)
     * @return the extracted contract, or {@code null} if the body starts with no JML
     *         specification clauses
     */
    public static @Nullable LambdaContractSpec extract(BlockStmt block, boolean remove) {
        List<JmlDoc> docs = new ArrayList<>();
        // Iterate over a snapshot: removing JML statements from the block during iteration
        // over the live NodeList would throw a ConcurrentModificationException.
        List<Statement> stmts = new ArrayList<>(block.getStatements());
        for (Statement stmt : stmts) {
            if (!(stmt instanceof JmlDocStmt jml)) {
                break;
            }
            docs.addAll(jml.getJmlComments());
            if (remove) {
                stmt.remove();
            }
        }
        return fromJmlDocs(docs);
    }

    /**
     * Extracts the specification clauses written in the given JML comments (e.g. the leading
     * {@link JmlDocStmt} of a lambda body, or the class-level JML comments preceding the target
     * method of a method reference). Returns {@code null} if the comments contain no clauses.
     */
    public static @Nullable LambdaContractSpec fromJmlDocs(List<JmlDoc> docs) {
        if (docs.isEmpty()) {
            return null;
        }
        LambdaContractSpec spec = new LambdaContractSpec();
        for (JmlDoc doc : docs) {
            for (String line : normalize(doc.getContent())) {
                Clause c = clauseOf(line);
                if (c != null) {
                    spec.add(c);
                }
            }
        }
        return spec.clauses.isEmpty() ? null : spec;
    }

    /**
     * Rewrites the identifiers of all clause bodies with the given name mapping. Used to
     * rename the parameters of a method reference target to the parameter names of the
     * synthetic lambda expression (Def. 8, "Application: Method References").
     */
    public void renameIdentifiers(Map<String, String> rename) {
        if (rename.isEmpty()) {
            return;
        }
        for (int i = 0; i < clauses.size(); i++) {
            Clause c = clauses.get(i);
            String expr = rewrite(c.expression(), rename::get);
            if (!expr.equals(c.expression())) {
                clauses.set(i, new Clause(c.kind(), expr));
            }
        }
    }

    /**
     * An identifier-like token of a clause body together with its syntactic neighborhood.
     *
     * @param text the token text, including the leading {@code \} of JML escapes (e.g.
     *        {@code \result}) but without any surrounding whitespace
     * @param identifier whether this part is an identifier-like token (as opposed to verbatim
     *        operator/whitespace text)
     * @param prevDot is the preceding non-whitespace character a {@code .} (a qualified
     *        name component, e.g. {@code PI} in {@code Math.PI} or {@code this} in
     *        {@code Outer.this})
     * @param nextDot is the following non-whitespace character a {@code .} (a receiver or
     *        type name, e.g. {@code Math} in {@code Math.PI} or {@code x} in {@code x.y})
     * @param nextParen is the following non-whitespace character a {@code (} (a method or
     *        operator name, e.g. {@code abs} in {@code Math.abs(x)})
     */
    public record Part(String text, boolean identifier, boolean prevDot, boolean nextDot,
            boolean nextParen) {
    }

    /**
     * Splits a clause body into identifier-like tokens and verbatim text, marking each
     * identifier with its syntactic neighborhood so that callers can decide locally which
     * tokens to substitute.
     */
    public static List<Part> parts(String source) {
        List<Part> result = new ArrayList<>();
        int i = 0;
        int n = source.length();
        while (i < n) {
            if (isIdentStart(source.charAt(i))) {
                int end = i + 1;
                while (end < n && isIdentPart(source.charAt(end))) {
                    end++;
                }
                result.add(new Part(source.substring(i, end), true, prevDot(source, i),
                    nextDot(source, end), nextParen(source, end)));
                i = end;
            } else if (source.charAt(i) == '\\' && i + 1 < n
                    && isIdentStart(source.charAt(i + 1))) {
                // JML escape identifier: \result, \old, \nothing, ...
                int end = i + 2;
                while (end < n && isIdentPart(source.charAt(end))) {
                    end++;
                }
                String text = source.substring(i, end);
                result.add(
                    new Part(text, true, prevDot(source, i), nextDot(source, end),
                        nextParen(source, end)));
                i = end;
            } else {
                int end = i + 1;
                while (end < n && !isIdentStart(source.charAt(end))
                        && !(source.charAt(end) == '\\' && end + 1 < n
                                && isIdentStart(source.charAt(end + 1)))) {
                    end++;
                }
                result.add(new Part(source.substring(i, end), false, source.charAt(i) == '.', false,
                    false));
                i = end;
            }
        }
        return result;
    }

    /**
     * Applies {@code mapper} to every identifier token that is not a qualified-name component
     * (i.e. not preceded by a dot) and returns the resulting text. A {@code null} return keeps
     * the token verbatim.
     */
    private static String rewrite(String source, UnaryOperator<String> mapper) {
        StringBuilder sb = new StringBuilder();
        for (Part p : parts(source)) {
            if (p.identifier() && !p.prevDot()) {
                String rep = mapper.apply(p.text());
                sb.append(rep == null ? p.text() : rep);
            } else {
                sb.append(p.text());
            }
        }
        return sb.toString();
    }

    private static boolean prevDot(String source, int begin) {
        for (int i = begin - 1; i >= 0; i--) {
            char c = source.charAt(i);
            if (!Character.isWhitespace(c)) {
                return c == '.';
            }
        }
        return false;
    }

    private static boolean nextDot(String source, int end) {
        for (int i = end; i < source.length(); i++) {
            char c = source.charAt(i);
            if (!Character.isWhitespace(c)) {
                return c == '.';
            }
        }
        return false;
    }

    private static boolean nextParen(String source, int end) {
        for (int i = end; i < source.length(); i++) {
            char c = source.charAt(i);
            if (!Character.isWhitespace(c)) {
                return c == '(';
            }
        }
        return false;
    }

    private static boolean isIdentStart(char c) {
        return Character.isJavaIdentifierStart(c);
    }

    private static boolean isIdentPart(char c) {
        return Character.isJavaIdentifierPart(c) || c == '$';
    }

    /**
     * Strips the JML comment markers ({@code //@}, {@code /*@ ... @*}{@code /} and the line
     * leaders {@code @}) from the content of a single JML comment, resulting in one text line
     * per JML entity.
     */
    private static List<String> normalize(String content) {
        String s = content.replace("/*@", "").replace("*/", "");
        List<String> lines = new ArrayList<>();
        for (String line : s.split("\\r?\\n")) {
            String t = line.trim();
            if (t.startsWith("//@")) {
                t = t.substring(3).trim();
            } else if (t.startsWith("@")) {
                t = t.substring(1).trim();
            }
            if (!t.isEmpty()) {
                lines.add(t);
            }
        }
        return lines;
    }

    /**
     * Splits a normalized JML line {@code keyword expression;} into a clause. {@code null} for
     * lines that are no specification clause (e.g. {@code set} assignments or plain comments).
     */
    private static @Nullable Clause clauseOf(String line) {
        String[] parts = line.split("\\s+", 2);
        if (parts.length != 2) {
            return null;
        }
        ClauseKind kind = ClauseKind.fromKeyword(parts[0]);
        if (kind == null) {
            return null;
        }
        String expr = parts[1].trim();
        while (expr.endsWith(";")) {
            expr = expr.substring(0, expr.length() - 1).trim();
        }
        return expr.isEmpty() ? null : new Clause(kind, expr);
    }
}
