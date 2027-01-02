/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic;

import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.TestJavaInfo;
import de.uka.ilkd.key.java.ast.expression.literal.DoubleLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.FloatLiteral;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;

// JUnit initializes these fields per test (@BeforeEach); the Initialization Checker
// cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class TestTermBuilder {
    // lazily initialized proof aggregate, cached across tests
    private static @Nullable Proof PROOF = null;
    private Services services;
    private TermBuilder tb;

    @BeforeEach
    public void setUp() {
        if (PROOF == null) {
            final ProofAggregate agg = HelperClassForTests.parse(Paths.get(TestJavaInfo.testfile));
            PROOF = agg.getFirstProof();
        }

        services = Objects.requireNonNull(PROOF, "proof must have been parsed in setUp")
                .getServices().copy(false);
        tb = services.getTermBuilder();
    }


    /**
     * Test number conversion
     */
    private void checkDigits(JTerm number, int[] expected, IntegerLDT intLDT,
            boolean isNonNegative) {
        assertSame(intLDT.getNumberSymbol(), number.op());
        number = number.sub(0);

        if (!isNonNegative) {
            assertSame(intLDT.getNegativeNumberSign(), number.op());
            number = number.sub(0);
        }

        int count = expected.length;
        for (; number.arity() == 1; number = number.sub(0)) {
            assertSame(intLDT.getNumberLiteralFor(expected[--count]), number.op());
        }

        assertSame(intLDT.getNumberTerminator(), number.op());
    }

    @Test
    public void testNumberIsNegativeInt() {
        String[] numbers =
            { "-4096", "-1", "" + Integer.MIN_VALUE, "" + Long.MIN_VALUE };
        int[][] expected = { { 4, 0, 9, 6 }, { 1 }, { 2, 1, 4, 7, 4, 8, 3, 6, 4, 8 },
            { 9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 8 } };
        for (int i = 0; i < numbers.length; i++) {
            checkDigits(tb.zTerm(numbers[i]), expected[i],
                services.getTypeConverter().getIntegerLDT(), false);
        }
    }

    @Test
    public void testNumberIsPositiveInt() {
        String[] numbers =
            { "4096", "1", "0", "" + Integer.MAX_VALUE, "" + Long.MAX_VALUE };
        int[][] expected =
            { { 4, 0, 9, 6 }, { 1 }, { 0 }, { 2, 1, 4, 7, 4, 8, 3, 6, 4, 7 },
                { 9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 7 } };
        for (int i = 0; i < numbers.length; i++) {
            checkDigits(tb.zTerm(numbers[i]), expected[i],
                services.getTypeConverter().getIntegerLDT(), true);
        }
    }

    @Test
    public void testNumberIsVeryBigPositiveInteger() {
        String number = "16576152376524231864936749621436926134961274698712643261489762897364";
        int[] expected = { 1, 6, 5, 7, 6, 1, 5, 2, 3, 7, 6, 5, 2, 4, 2, 3, 1, 8, 6, 4, 9,
            3, 6, 7, 4, 9, 6, 2, 1, 4, 3, 6, 9, 2, 6, 1, 3, 4, 9, 6, 1, 2, 7, 4, 6, 9, 8, 7, 1, 2,
            6, 4, 3, 2, 6, 1, 4, 8, 9, 7, 6, 2, 8, 9, 7, 3, 6, 4 };

        checkDigits(tb.zTerm(number), expected, services.getTypeConverter().getIntegerLDT(), true);
    }


    @Test
    public void testNumberIsVerySmallNegativeInteger() {
        String number = "-16576152376524231864936749621436926134961274698712643261489762897364";
        int[] expected = { 1, 6, 5, 7, 6, 1, 5, 2, 3, 7, 6, 5, 2, 4, 2, 3, 1, 8, 6, 4, 9,
            3, 6, 7, 4, 9, 6, 2, 1, 4, 3, 6, 9, 2, 6, 1, 3, 4, 9, 6, 1, 2, 7, 4, 6, 9, 8, 7, 1, 2,
            6, 4, 3, 2, 6, 1, 4, 8, 9, 7, 6, 2, 8, 9, 7, 3, 6, 4 };
        checkDigits(tb.zTerm(number), expected, services.getTypeConverter().getIntegerLDT(), false);
    }

    private void testDoubleLongPatterns(String number) {
        double doubleVal = Double.parseDouble(number);
        JTerm doubleTerm = tb.dfpTerm(doubleVal);
        // literal decoding never consults the children parameter, so null is deliberate
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        DoubleLiteral literal =
            services.getTypeConverter().getDoubleLDT().translateTerm(doubleTerm, null, services);
        assertEquals(doubleVal, Double.parseDouble(literal.getValue()),
            "for double value " + number);
    }

    @Test
    public void testDoubleLongPatterns() {
        testDoubleLongPatterns("1");
        testDoubleLongPatterns("0.");
        testDoubleLongPatterns("-1");
        testDoubleLongPatterns("-0.");
        testDoubleLongPatterns("123.33");
        testDoubleLongPatterns("123e-2");
        testDoubleLongPatterns("22e307");
        testDoubleLongPatterns("-22e307");
    }

    private void testFloatPatterns(String number) {
        float floatval = Float.parseFloat(number);
        JTerm floatTerm = tb.fpTerm(floatval);
        // literal decoding never consults the children parameter, so null is deliberate; the
        // guard is crash-equivalent (a null result previously threw NPE at literal.getValue())
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        FloatLiteral literal = Objects.requireNonNull(
            services.getTypeConverter().getFloatLDT().translateTerm(floatTerm, null, services),
            "float literal term must decode back to a float literal");
        assertEquals(floatval, Float.parseFloat(literal.getValue()), "for double value " + number);
    }

    @Test
    public void testFloatPatterns() {
        testFloatPatterns("1");
        testFloatPatterns("0.");
        testFloatPatterns("-1");
        testFloatPatterns("-0.");
        testFloatPatterns("123.33");
        testFloatPatterns("123e-2");
        testFloatPatterns("22e37");
        testFloatPatterns("-22e37");
    }

}
