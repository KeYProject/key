/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.net.URI;
import java.nio.file.Path;

import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.util.parsing.BuildingException;

import org.key_project.util.parsing.Location;
import org.key_project.util.parsing.Position;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.jml.clauses.JmlClause;
import org.jspecify.annotations.NonNull;

/**
 * Parses JML fragments with JMLtk and provides the thin helpers used by the KeY front-end.
 */
public final class JmlFacade {

    private static final ParserConfiguration CONFIGURATION =
        new ParserConfiguration().setProcessJml(true).setStoreTokens(true);

    private JmlFacade() {
    }

    public static void clearCaches() {
        // JMLtk's JavaParser does not keep a static ANTLR DFA cache.
    }

    public static @NonNull PositionedString positionedString(@NonNull Node node,
            @NonNull String text) {
        URI uri = node.findCompilationUnit()
                .flatMap(CompilationUnit::getStorage)
                .map(CompilationUnit.Storage::getPath)
                .map(Path::toUri)
                .orElse(null);
        Position position = node.getRange()
                .map(r -> Position.newOneBased(r.begin.line, r.begin.column))
                .orElse(Position.UNDEFINED);
        return new PositionedString(text, new Location(uri, position));
    }

    public static @NonNull Expression parseExpr(@NonNull PositionedString expr) {
        Expression result = parseExpression(expr.text, expr.getLocation());
        return result;
    }

    public static @NonNull Expression parseExpr(String expr) {
        return parseExpression(expr, null);
    }

    private static Expression parseExpression(String text, Location location) {
        text = stripComments(text);
        ParserConfiguration config = new ParserConfiguration().setProcessJml(true)
                .setStoreTokens(true);
        JavaParser parser = new JavaParser(config);
        ParseResult<Expression> result = parser.parseJmlExpression(text);
        if (!result.isSuccessful() || result.getResult().isEmpty()) {
            throw error(text, result, location);
        }
        Expression expression = result.getResult().get();
        if (location != null) {
            expression.setData(JmlAst.LOCATION_KEY, location);
        }
        return expression;
    }

    private static String stripComments(String text) {
        StringBuilder out = new StringBuilder(text.length());
        boolean line = false;
        boolean block = false;
        boolean string = false;
        boolean ch = false;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            char next = i + 1 < text.length() ? text.charAt(i + 1) : '\0';
            if (line) {
                if (c == '\n') {
                    line = false;
                    out.append(c);
                }
                continue;
            }
            if (block) {
                if (c == '*' && next == '/') {
                    block = false;
                    i++;
                }
                continue;
            }
            if (string) {
                out.append(c);
                if (c == '\\' && i + 1 < text.length()) {
                    out.append(text.charAt(++i));
                } else if (c == '"') {
                    string = false;
                }
                continue;
            }
            if (ch) {
                out.append(c);
                if (c == '\\' && i + 1 < text.length()) {
                    out.append(text.charAt(++i));
                } else if (c == '\'') {
                    ch = false;
                }
                continue;
            }
            if (c == '"') {
                string = true;
                out.append(c);
            } else if (c == '\'') {
                ch = true;
                out.append(c);
            } else if (c == '/' && next == '/') {
                line = true;
                i++;
            } else if (c == '/' && next == '*') {
                block = true;
                i++;
            } else {
                out.append(c);
            }
        }
        return out.toString().strip();
    }

    public static @NonNull JmlClause parseClause(@NonNull String content) {
        return parseClause(new PositionedString(content));
    }

    public static @NonNull JmlClause parseClause(@NonNull PositionedString content) {
        ParserConfiguration config = new ParserConfiguration().setProcessJml(true)
                .setStoreTokens(true);
        JavaParser parser = new JavaParser(config);
        ParseResult<JmlClause> result = parser.parseJmlClause(content.text);
        if (!result.isSuccessful() || result.getResult().isEmpty()) {
            throw error(content.text, result, content.getLocation());
        }
        JmlClause clause = result.getResult().get();
        clause.setData(JmlAst.LOCATION_KEY, content.getLocation());
        return clause;
    }

    private static BuildingException error(String text, ParseResult<?> result,
            Location location) {
        String message = result.getProblems().isEmpty() ? "Cannot parse JML: " + text
                : result.getProblems().stream().map(Object::toString)
                        .reduce("", (a, b) -> a + (a.isEmpty() ? "" : "\n") + b);
        Location loc = location == null ? new Location(null, Position.UNDEFINED) : location;
        return new BuildingException(loc, message);
    }
}
