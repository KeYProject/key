/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.BooleanLiteralExpr;
import com.github.javaparser.ast.expr.CharLiteralExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.IntegerLiteralExpr;
import com.github.javaparser.ast.expr.StringLiteralExpr;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The value of a JLS 4.12.4 constant variable is its initializer converted to the declared type,
 * so {@code static final char C = 97;} folds to {@code 'a'} and {@code static final int K = 'a';}
 * folds to {@code 97}.
 */
class ConstantExpressionEvaluatorTest {

    private static final JavaParser PARSER = new JavaParser(new ParserConfiguration()
            .setLanguageLevel(ParserConfiguration.LanguageLevel.RAW)
            .setSymbolResolver(new JavaSymbolSolver(
                new CombinedTypeSolver(new ReflectionTypeSolver()))));

    private static Expression evaluate(String source, String expression)
            throws EvaluationException {
        CompilationUnit cu = PARSER.parse(source).getResult().orElseThrow();
        Expression expr = cu.findAll(Expression.class).stream()
                .filter(e -> e.toString().equals(expression))
                .findFirst()
                .orElseThrow();
        return new ConstantExpressionEvaluator().evaluate(expr);
    }

    @Test
    void foldsFieldCharConstantToCharacter() throws EvaluationException {
        Expression out = evaluate("""
                class T {
                    static final char C = 97;
                    int m() { return C; }
                }
                """, "C");
        assertInstanceOf(CharLiteralExpr.class, out);
        assertEquals('a', out.asCharLiteralExpr().asChar());
    }

    @Test
    void foldsFieldIntConstantFromCharacter() throws EvaluationException {
        Expression out = evaluate("""
                class T {
                    static final int K = 'a';
                    int m() { return K; }
                }
                """, "K");
        assertInstanceOf(IntegerLiteralExpr.class, out);
        assertEquals(97, out.asIntegerLiteralExpr().asNumber().intValue());
    }

    @Test
    void foldsLocalCharConstantToCharacter() throws EvaluationException {
        Expression out = evaluate(
            "class T { int m() { final char C = 97; return C; } }", "C");
        assertInstanceOf(CharLiteralExpr.class, out);
        assertEquals('a', out.asCharLiteralExpr().asChar());
    }

    @Test
    void foldsCharConstantWithinRange() throws EvaluationException {
        // char constant 65535 stays a char, not an overflowing int
        Expression out = evaluate(
            "class T { static final char C = 65535; int m() { return C; } }", "C");
        assertInstanceOf(CharLiteralExpr.class, out);
        assertEquals(65535, out.asCharLiteralExpr().asChar());
    }

    @Test
    void foldsCharConstantInArithmetic() throws EvaluationException {
        // A char operand promotes to int, so the folded char must still participate in arithmetic
        Expression out = evaluate(
            "class T { static final char C = 97; int m() { return C + 3; } }", "C + 3");
        assertInstanceOf(IntegerLiteralExpr.class, out);
        assertEquals(100, out.asIntegerLiteralExpr().asNumber().intValue());
    }

    @Test
    void foldsCharConstantInComparison() throws EvaluationException {
        Expression out = evaluate(
            "class T { static final char C = 97; int m() { return (C == 97) ? 1 : 0; } }",
            "C == 97");
        assertInstanceOf(BooleanLiteralExpr.class, out);
        assertTrue(out.asBooleanLiteralExpr().getValue());
    }

    @Test
    void foldsIntConstantFromCharacterInComparison() throws EvaluationException {
        // int K = 'a' folds to 97, so K == 97 folds to true (before the declared-type
        // conversion it folded a Character and compared to 97 as false)
        Expression out = evaluate(
            "class T { static final int K = 'a'; int m() { return (K == 97) ? 1 : 0; } }",
            "K == 97");
        assertInstanceOf(BooleanLiteralExpr.class, out);
        assertTrue(out.asBooleanLiteralExpr().getValue());
    }

    @Test
    void foldsStringConcatenationWithCharConstant() throws EvaluationException {
        Expression out = evaluate("""
                class T {
                    static final char C = 97;
                    String m() { return "" + C; }
                }
                """, "\"\" + C");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("a", out.asStringLiteralExpr().asString());
    }

    @Test
    void foldsStringConcatenationWithIntConstant() throws EvaluationException {
        Expression out = evaluate("""
                class T {
                    static final int K = 'a';
                    String m() { return "" + K; }
                }
                """, "\"\" + K");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("97", out.asStringLiteralExpr().asString());
    }

    @Test
    void foldsStringConcatenationWithNullAndBoolean() throws EvaluationException {
        Expression out = evaluate(
            "class T { String m() { return \"x\" + null + true; } }",
            "\"x\" + null + true");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("xnulltrue", out.asStringLiteralExpr().asString());
    }

    @Test
    void foldsStringConcatenationWithDouble() throws EvaluationException {
        Expression out = evaluate(
            "class T { String m() { return \"\" + 1.5; } }",
            "\"\" + 1.5");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("1.5", out.asStringLiteralExpr().asString());
    }

    @Test
    void doesNotFoldStringConcatenationWithNonConstantOperand() {
        // A non-final field is not a constant variable (JLS 4.12.4), so the record-like
        // "Name[" + "name=" + name + "]" is not a compile-time constant (JLS 15.29) and
        // must not fold to a literal, in particular not to one containing "null".
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String name; String m() { return \"Name[\" + \"name=\" + name + \"]\"; } }",
            "\"Name[\" + \"name=\" + name + \"]\""));
    }

    @Test
    void doesNotFoldEqualityWithNonConstantOperand() {
        // Equality with a non-constant operand must stay open, not fold to true/false.
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String name; boolean m() { return name == null; } }",
            "name == null"));
    }
}
