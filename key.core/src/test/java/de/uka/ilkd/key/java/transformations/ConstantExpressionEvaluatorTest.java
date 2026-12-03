/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;

import java.util.Optional;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.params.provider.Arguments.arguments;

/**
 * Compares the values of constant variables with the values that Java computes.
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

    private static Optional<Object> valueOfX(String type, String initializer) {
        var configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_21)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        var unit = new JavaParser(configuration).parse(CONTEXT.formatted(type, initializer))
                .getResult().orElseThrow();
        VariableDeclarator x = unit.findFirst(VariableDeclarator.class,
            v -> v.getNameAsString().equals("X")).orElseThrow();
        return new ConstantExpressionEvaluator().valueOf(x);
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

    @Test
    void literalOfNegativeNumber() throws EvaluationException {
        assertEquals("-5", new ConstantExpressionEvaluator().evaluate("2 - 7").toString());
    }
}
