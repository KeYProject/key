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
import static org.junit.jupiter.api.Assertions.assertFalse;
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
    void doesNotFoldStringConcatenationWithNull() {
        // The null literal is not a primitive or String literal, hence not a constant
        // expression (JLS 15.29): ("a" + null) == "anull" is false in Java at run time,
        // so "a" + null must not fold (in particular not to "anull").
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { boolean m() { return (\"a\" + null) == \"anull\"; } }",
            "\"a\" + null"));
    }

    @Test
    void doesNotFoldMethodCall() {
        // A call is not a constant expression (JLS 15.29). Folding it would remove the
        // call, including its side effects, from the program.
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String id(String s) { return \"x\"; } "
                + "String m() { return \"a\" + id(\"b\"); } }",
            "\"a\" + id(\"b\")"));
    }

    @Test
    void doesNotFoldArrayAccess() {
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String m(String[] arr) { return \"a\" + arr[1]; } }",
            "\"a\" + arr[1]"));
    }

    @Test
    void doesNotFoldConditionalWithNonConstantCondition() {
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String m(boolean flag) { return \"a\" + (flag ? \"b\" : \"c\"); } }",
            "\"a\" + (flag ? \"b\" : \"c\")"));
    }

    @Test
    void doesNotFoldObjectCreation() {
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String m() { return \"a\" + new String(\"b\"); } }",
            "\"a\" + new String(\"b\")"));
    }

    @Test
    void foldsConditionalWithConstantCondition() throws EvaluationException {
        Expression out = evaluate(
            "class T { String m() { return \"a\" + (true ? \"b\" : \"c\"); } }",
            "\"a\" + (true ? \"b\" : \"c\")");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("ab", out.asStringLiteralExpr().asString());
    }

    @Test
    void foldsPrimitiveCastToChar() throws EvaluationException {
        // (char) 98 promotes to int in the concatenation: Java prints "b"
        Expression out = evaluate(
            "class T { String m() { return \"\" + (char) 98; } }",
            "\"\" + (char) 98");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("b", out.asStringLiteralExpr().asString());
    }

    @Test
    void foldsPrimitiveCastToInt() throws EvaluationException {
        // (int) 'a' is the int 97: Java prints "97", not "a"
        Expression out = evaluate(
            "class T { String m() { return \"\" + (int) 'a'; } }",
            "\"\" + (int) 'a'");
        assertInstanceOf(StringLiteralExpr.class, out);
        assertEquals("97", out.asStringLiteralExpr().asString());
    }

    @Test
    void doesNotFoldCastToReferenceType() throws EvaluationException {
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String m(String x) { return \"a\" + (String) x; } }",
            "\"a\" + (String) x"));
    }

    @Test
    void foldsLongEqualityExactly() throws EvaluationException {
        // 9007199254740993 and 9007199254740992 are distinct longs that merge in double
        // precision; the fold must keep false, not the double-merged true
        Expression out = evaluate(
            "class T { static final long A = 9007199254740993L; "
                + "static final long B = 9007199254740992L; "
                + "boolean m() { return A == B; } }",
            "A == B");
        assertInstanceOf(BooleanLiteralExpr.class, out);
        assertFalse(out.asBooleanLiteralExpr().getValue());
    }

    @Test
    void foldsStringLiteralWithEscapingRoundTrip() throws EvaluationException {
        // "a" + '\n' must survive a print/parse round trip even though the folded value
        // contains a control character, and "a" + '\\' + "n" keeps its backslash
        var cce = new ConstantExpressionEvaluator();
        StringLiteralExpr newline = cce.evaluate("\"a\" + '\\n'").asStringLiteralExpr();
        assertEquals("a\n", newline.asString());
        assertEquals("a\n",
            cce.evaluate(newline.toString()).asStringLiteralExpr().asString());
        StringLiteralExpr backslash = cce.evaluate("\"a\" + '\\\\' + \"n\"").asStringLiteralExpr();
        assertEquals("a\\n", backslash.asString());
        assertEquals("a\\n",
            cce.evaluate(backslash.toString()).asStringLiteralExpr().asString());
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

    private static String foldToString(String members, String expression)
            throws EvaluationException {
        Expression out = evaluate("class T { " + members + " }", expression);
        assertInstanceOf(StringLiteralExpr.class, out);
        return out.asStringLiteralExpr().asString();
    }

    @Test
    void conditionalOfCharAndFittingIntConstantHasTypeChar() throws EvaluationException {
        // JLS 15.25: char and an int constant that is representable in char give char.
        assertEquals("b", foldToString(
            "String m() { return \"\" + (false ? 'a' : 98); }", "\"\" + (false ? 'a' : 98)"));
        assertEquals("\u0001", foldToString(
            "String m() { return \"\" + (true ? 1 : 'a'); }", "\"\" + (true ? 1 : 'a')"));
    }

    @Test
    void conditionalOfCharAndTooLargeIntConstantHasTypeInt() throws EvaluationException {
        assertEquals("97", foldToString(
            "String m() { return \"\" + (true ? 'a' : 70000); }",
            "\"\" + (true ? 'a' : 70000)"));
    }

    @Test
    void conditionalOfIntAndDoubleHasTypeDouble() throws EvaluationException {
        assertEquals("1.0", foldToString(
            "String m() { return \"\" + (true ? 1 : 2.0); }", "\"\" + (true ? 1 : 2.0)"));
    }

    @Test
    void conditionalOfIntAndLongHasTypeLong() throws EvaluationException {
        Expression out = evaluate(
            "class T { long m() { return true ? 1 : 2L; } }", "true ? 1 : 2L");
        assertEquals("1L", out.toString());
    }

    @Test
    void conditionalOfByteAndShortHasTypeShort() throws EvaluationException {
        assertEquals("-56", foldToString(
            "String m() { return \"\" + (true ? (byte) 200 : (short) 1); }",
            "\"\" + (true ? (byte) 200 : (short) 1)"));
    }

    @Test
    void conditionalOfBooleansFolds() throws EvaluationException {
        Expression out = evaluate(
            "class T { boolean m() { return false ? true : false; } }", "false ? true : false");
        assertInstanceOf(BooleanLiteralExpr.class, out);
        assertFalse(out.asBooleanLiteralExpr().getValue());
    }

    @Test
    void doesNotFoldConditionalWithNonConstantUnselectedBranch() {
        // All three operands must be constant (JLS 15.29), although only one is selected.
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String s; String m() { return \"x\" + (true ? \"a\" : s); } }",
            "\"x\" + (true ? \"a\" : s)"));
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { String id(String s) { return s; } "
                + "String m() { return \"x\" + (false ? id(\"a\") : \"b\"); } }",
            "\"x\" + (false ? id(\"a\") : \"b\")"));
    }

    @Test
    void doesNotFoldConditionalOfStringAndNumber() {
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { Object m() { return true ? \"a\" : 1; } }", "true ? \"a\" : 1"));
    }

    @Test
    void floatLiteralKeepsTypeFloat() throws EvaluationException {
        // 16777217f is rounded to the float 1.6777216E7.
        assertEquals("1.6777216E7", foldToString(
            "String m() { return \"\" + 16777217f; }", "\"\" + 16777217f"));
        assertEquals("1.6777217E7", foldToString(
            "String m() { return \"\" + 16777217d; }", "\"\" + 16777217d"));
    }

    @Test
    void foldsQualifiedConstantVariable() throws EvaluationException {
        assertEquals("ab", foldToString(
            "static final String S = \"b\"; String m() { return \"a\" + T.S; }",
            "\"a\" + T.S"));
    }

    @Test
    void foldsQualifiedConstantVariableOfSecondDeclarator() throws EvaluationException {
        assertEquals("ab", foldToString(
            "static final String R = \"x\", S = \"b\"; String m() { return \"a\" + T.S; }",
            "\"a\" + T.S"));
    }

    @Test
    void doesNotFoldQualifiedFieldOfReferenceType() {
        // A constant variable has a primitive type or the type String (JLS 4.12.4).
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { static final Object O = \"b\"; String m() { return \"a\" + T.O; } }",
            "\"a\" + T.O"));
    }

    @Test
    void doesNotFoldQualifiedFieldWithoutInitializer() {
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { static final String S; static { S = \"b\"; } "
                + "String m() { return \"a\" + T.S; } }",
            "\"a\" + T.S"));
    }

    @Test
    void doesNotFoldFieldAccessOnExpression() {
        // Only TypeName.Identifier is a constant expression (JLS 15.29).
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { static final String S = \"b\"; T self() { return this; } "
                + "String m() { return \"a\" + self().S; } }",
            "\"a\" + self().S"));
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { static final String S = \"b\"; String m(T t) { return \"a\" + t.S; } }",
            "\"a\" + t.S"));
        assertThrows(EvaluationException.class, () -> evaluate(
            "class T { static final String S = \"b\"; String m() { return \"a\" + this.S; } }",
            "\"a\" + this.S"));
    }

    @Test
    void conditionalOfLongAndFloatHasTypeFloat() throws EvaluationException {
        assertEquals("1.0", foldToString(
            "String m() { return \"\" + (true ? 1L : 2.0f); }", "\"\" + (true ? 1L : 2.0f)"));
    }

    @Test
    void conditionalOfByteAndCharHasTypeInt() throws EvaluationException {
        assertEquals("97", foldToString(
            "String m() { return \"\" + (false ? (byte) 1 : 'a'); }",
            "\"\" + (false ? (byte) 1 : 'a')"));
    }

    @Test
    void foldsCastOfCharToFloatingPointType() throws EvaluationException {
        assertEquals("97.0", foldToString(
            "String m() { return \"\" + (double) 'a'; }", "\"\" + (double) 'a'"));
        assertEquals("97.0", foldToString(
            "String m() { return \"\" + (float) 'a'; }", "\"\" + (float) 'a'"));
    }
}
