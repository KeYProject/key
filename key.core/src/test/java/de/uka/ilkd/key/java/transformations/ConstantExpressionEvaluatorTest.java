/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;

import java.util.Optional;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.stmt.ReturnStmt;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.params.provider.Arguments.arguments;

/**
 * Compares the values of constant variables and constant expressions with the values that Java
 * computes.
 */
class ConstantExpressionEvaluatorTest {
    private static final String CONTEXT = """
            class C extends B implements I {
                static final int ONE = 1, TWO = 2;
                static final String S = "ab";
                final int instance = 3;
                static int notFinal = 4;
                static final Integer BOXED = 5;
                static final int CALL = f(3);
                static final int CYCLE = C.CYCLE + 1;
                @Deprecated static final int ANNOTATED = 6;
                int v;
                static int f(int i) { return i + 1; }
                static final %s X = %s;
            }
            class B { static final int P = 8, Q = 9; }
            interface I { int K = 7; }
            """;

    private static final String EXPRESSION_CONTEXT = """
            class T {
                static final char C = 97, MAX = 65535;
                static final int K = 'a';
                static final long A = 9007199254740993L, B = 9007199254740992L;
                static final String S = "b", U = "c";
                static final Object OBJECT = "b";
                static final String BLANK;
                static { BLANK = "b"; }
                String name;
                T self() { return this; }
                static String id(String s) { return s; }
                Object m(boolean flag, String[] arr, String x, T t) {
                    final char L = 97;
                    return %s;
                }
            }
            """;

    private static CompilationUnit parse(String source) {
        var configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_21)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        return new JavaParser(configuration).parse(source).getResult().orElseThrow();
    }

    private static Optional<Object> valueOfX(String type, String initializer) {
        var unit = parse(CONTEXT.formatted(type, initializer));
        VariableDeclarator x = unit.findFirst(VariableDeclarator.class,
            v -> v.getNameAsString().equals("X")).orElseThrow();
        return new ConstantExpressionEvaluator().valueOf(x);
    }

    /** Returns the literal of the expression that {@code m} returns. */
    private static String literalOf(String expression) throws EvaluationException {
        Expression returned = parse(EXPRESSION_CONTEXT.formatted(expression))
                .findFirst(MethodDeclaration.class, m -> m.getNameAsString().equals("m"))
                .flatMap(m -> m.findFirst(ReturnStmt.class))
                .flatMap(ReturnStmt::getExpression).orElseThrow();
        return new ConstantExpressionEvaluator().evaluate(returned).toString();
    }

    static Arguments[] constants() {
        return new Arguments[] {
            arguments("int", "0x10 + 010 + 0b101 + 1_000", 0x10 + 010 + 0b101 + 1_000),
            arguments("int", "-2147483648", Integer.MIN_VALUE),
            arguments("int", "0xFFFFFFFF", -1),
            arguments("int", "2147483647 + 1", Integer.MIN_VALUE),
            arguments("int", "-7 / 2 * 10 + -7 % 3", -31),
            arguments("int", "1 << 33", 2),
            arguments("int", "-8 >>> 28", 15),
            arguments("int", "~5 & 12 | 1 ^ 2", ~5 & 12 | 1 ^ 2),
            arguments("int", "(int) 3000000000L", -1294967296),
            arguments("int", "(int) 3.9", 3),
            arguments("int", "'a' + 1", 98),
            arguments("int", "5 > 3 ? 1 : 2", 1),
            arguments("int", "TWO", 2),
            arguments("int", "C.TWO", 2),
            arguments("int", "C.ANNOTATED", 6),
            arguments("int", "K", 7),
            arguments("int", "I.K", 7),
            arguments("int", "Q", 9),
            arguments("int", "C.Q", 9),
            arguments("byte", "(byte) 300", (byte) 44),
            arguments("short", "(short) 40000", (short) -25536),
            arguments("char", "'\\n'", '\n'),
            arguments("char", "'\\\\'", '\\'),
            arguments("char", "65", 'A'),
            arguments("long", "5", 5L),
            arguments("long", "1L << 40", 1L << 40),
            arguments("long", "2000000000 * 2", -294967296L),
            arguments("long", "-9223372036854775808L", Long.MIN_VALUE),
            arguments("float", "1", 1f),
            arguments("float", "1.5f + 1", 2.5f),
            arguments("double", "1 / 2", 0.0),
            arguments("double", "1 / 2.0", 0.5),
            arguments("boolean", "5L == 5 && !false", true),
            arguments("boolean", "'a' != 97 || 0.5 >= 1", false),
            arguments("String", "\"a\" + 1 + 'c' + 2L + true + S", "a1c2trueab"),
            arguments("String", "\"\" + (true ? 'x' : 0)", "x"),
            arguments("String", "\"a\\n\\\"\\\\\"", "a\n\"\\"),
        };
    }

    @ParameterizedTest
    @MethodSource("constants")
    void constant(String type, String initializer, Object expected) {
        assertEquals(Optional.of(expected), valueOfX(type, initializer));
    }

    static Arguments[] notConstant() {
        return new Arguments[] {
            arguments("int", "f(3)"), arguments("int", "C.CALL"),
            arguments("int", "C.notFinal"), arguments("int", "BOXED"),
            arguments("int", "new C().v"), arguments("int", "new C().TWO"),
            arguments("int", "new int[] { 8, 9 }[1]"), arguments("int", "new int[3].length"),
            arguments("int", "notFinal++"), arguments("int", "1 / 0"),
            arguments("int", "C.CYCLE"), arguments("int[]", "new int[4]"),
            arguments("int[]", "{ 5 }"), arguments("Integer", "7"),
            arguments("Object", "\"ab\""), arguments("String", "null"),
            arguments("boolean", "S instanceof String"), arguments("Class<?>", "int.class"),
        };
    }

    @ParameterizedTest
    @MethodSource("notConstant")
    void notConstant(String type, String initializer) {
        assertEquals(Optional.empty(), valueOfX(type, initializer));
    }

    static Arguments[] constantExpressions() {
        return new Arguments[] {
            arguments("C", "'a'"),
            arguments("L", "'a'"),
            arguments("MAX", "'\uffff'"),
            arguments("K", "97"),
            arguments("C + 3", "100"),
            arguments("C == 97", "true"),
            arguments("K == 97", "true"),
            arguments("A == B", "false"),
            arguments("\"\" + C", "\"a\""),
            arguments("\"\" + K", "\"97\""),
            arguments("\"a\" + T.S", "\"ab\""),
            arguments("\"a\" + T.U", "\"ac\""),
            arguments("\"\" + (char) 98", "\"b\""),
            arguments("\"\" + (int) 'a'", "\"97\""),
            arguments("\"\" + (double) 'a'", "\"97.0\""),
            arguments("\"\" + (float) 'a'", "\"97.0\""),
            arguments("\"\" + 1.5", "\"1.5\""),
            arguments("\"\" + 16777217f", "\"1.6777216E7\""),
            arguments("\"\" + 16777217d", "\"1.6777217E7\""),
            arguments("\"a\" + (true ? \"b\" : \"c\")", "\"ab\""),
            arguments("\"\" + (false ? 'a' : 98)", "\"b\""),
            arguments("\"\" + (true ? 1 : 'a')", "\"\u0001\""),
            arguments("\"\" + (true ? 'a' : 70000)", "\"97\""),
            arguments("\"\" + (false ? (byte) 1 : 'a')", "\"97\""),
            arguments("\"\" + (true ? (byte) 200 : (short) 1)", "\"-56\""),
            arguments("\"\" + (true ? 1 : 2.0)", "\"1.0\""),
            arguments("\"\" + (true ? 1L : 2.0f)", "\"1.0\""),
            arguments("true ? 1 : 2L", "1L"),
            arguments("false ? true : false", "false"),
            arguments("\"a\" + '\\n'", "\"a\\n\""),
            arguments("\"a\" + '\\\\' + \"n\"", "\"a\\\\n\""),
        };
    }

    @ParameterizedTest
    @MethodSource("constantExpressions")
    void constantExpression(String expression, String literal) throws EvaluationException {
        assertEquals(literal, literalOf(expression));
    }

    static String[] notConstantExpressions() {
        return new String[] {
            "\"a\" + null", "\"a\" + id(\"b\")", "\"a\" + arr[1]",
            "\"a\" + (flag ? \"b\" : \"c\")", "\"a\" + new String(\"b\")", "\"a\" + (String) x",
            "\"Name[\" + \"name=\" + name + \"]\"", "name == null",
            "\"x\" + (true ? \"a\" : name)", "\"x\" + (false ? id(\"a\") : \"b\")",
            "true ? \"a\" : 1", "\"a\" + T.OBJECT", "\"a\" + T.BLANK",
            "\"a\" + self().S", "\"a\" + t.S", "\"a\" + this.S",
        };
    }

    @ParameterizedTest
    @MethodSource("notConstantExpressions")
    void notConstantExpression(String expression) {
        assertThrows(EvaluationException.class, () -> literalOf(expression));
    }

    @Test
    void literalOfNegativeNumber() throws EvaluationException {
        assertEquals("-5", new ConstantExpressionEvaluator().evaluate("2 - 7").toString());
    }
}
