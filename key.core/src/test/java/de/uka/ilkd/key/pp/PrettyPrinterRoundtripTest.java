/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.pp;

import java.net.URISyntaxException;
import java.net.URL;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.stream.Stream;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.equality.RenamingTermProperty;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Choice;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Pretty printer roundtrip test.
 * <p>
 * Any term that is pretty printed and then parsed again should be equal to the original term.
 *
 * @author Mattias Ulbrich
 */
public class PrettyPrinterRoundtripTest {

    public static final Choice WITH_FINAL = new Choice("immutable", "finalFields");
    public static final Choice WITHOUT_FINAL = new Choice("onHeap", "finalFields");
    private static KeyIO io;
    private static Services services;

    @BeforeAll
    public static void setup() {
        services = getServices();
        io = new KeyIO(services, services.getNamespaces());
    }

    @AfterAll
    public static void tearDown() {
        io = null;
    }

    private static final String[] CASES = {
        "1+1",
        "-1",
        "1.1d+0d",
        "-1d",
        // "-1r",
        "-1f",
        "1.1f+0f",
        // "union(empty, empty)",
        "(1 + 2) + 3", "1 + (2 + 3)", // for associativity checks
        "(true -> true) -> true", "true -> (true -> true)", // for associativity checks
        "(true & true) & true", "true & (true & true)", // for associativity checks
        "seqConcat(s1, s2)", "seqConcat(seqConcat(s1, s2), s3)",
        "seqConcat(s1, seqConcat(s2, s3))", // sequence concatenation, associativity
    };

    private static final String[] HEAP_CASES = {
        "self.f",
        "sub.f",
        "select<int>(heap, sub, C::#f)",
        "final<int>(self, C::#f)",
        "\\forall Field f; select<int>(heap, self, C::#f) = 0",
        "\\forall Field fvar; self.fvar = 0",
        "\\forall Field fvar; final<any>(self, fvar) = 0",
        "self.finf"
    };

    public static Stream<Arguments> getCases() {
        return Stream.concat(Stream.of(CASES), Stream.of(HEAP_CASES)).map(Arguments::of);
    }

    public static Stream<Arguments> getHeapCases() {
        return Stream.of(HEAP_CASES).map(Arguments::of);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("getCases")
    public void roundtrip(String termString) {
        services.getProof().getSettings().getChoiceSettings().updateWith(List.of(WITH_FINAL));
        JTerm term = io.parseExpression(termString);
        System.out.println("Original: " + term);
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), services);
        lp.printTerm(term);
        var string = lp.result();
        System.out.println("Pretty printed: " + string);
        JTerm term2 = io.parseExpression(string);
        System.out.println("Reparsed: " + term2);
        assertEqualModAlpha(term, term2);
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("getHeapCases")
    void roundtripWithoutFinal(String termString) {
        services.getProof().getSettings().getChoiceSettings().updateWith(List.of(WITHOUT_FINAL));
        JTerm term = io.parseExpression(termString);
        System.out.println("Original: " + term);
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), services);
        lp.printTerm(term);
        var string = lp.result();
        System.out.println("Pretty printed: " + string);
        JTerm term2 = io.parseExpression(string);
        System.out.println("Reparsed: " + term2);
        assertEqualModAlpha(term, term2);
    }

    /**
     * Sequence concatenation is printed with the standard infix operator {@code +} in the Unicode
     * notation used by the sequent view (issue #1329). For operands of sort {@code Seq} the parser
     * resolves {@code +} to {@code seqConcat}, so the printed form can be read back. A
     * left-associative chain of singletons is printed as the compact literal {@code ⟨t1, ..., tn⟩};
     * every other concatenation keeps the infix form, so distinct terms stay distinguishable.
     */
    private static final String[][] UNICODE_SEQ_CASES = {
        { "seqEmpty", "\u2329\u232A" },
        { "seqSingleton(1)", "\u23291\u232A" },
        { "seqSingleton(seqSingleton(1))", "\u2329\u23291\u232A\u232A" },
        { "seqConcat(s1, s2)", "s1 + s2" },
        { "seqConcat(seqConcat(s1, s2), s3)", "s1 + s2 + s3" },
        { "seqConcat(s1, seqConcat(s2, s3))", "s1 + (s2 + s3)" },
        { "seqConcat(seqSingleton(1), seqSingleton(2))", "\u23291, 2\u232A" },
        { "seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), seqSingleton(3))",
            "\u23291, 2, 3\u232A" },
        { "seqConcat(seqSingleton(1), seqConcat(seqSingleton(2), seqSingleton(3)))",
            "\u23291\u232A + \u23292, 3\u232A" },
        { "seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), "
            + "seqConcat(seqSingleton(3), seqSingleton(4)))",
            "\u23291, 2\u232A + \u23293, 4\u232A" },
        { "seqConcat(seqSingleton(1), seqEmpty)", "\u23291\u232A + \u2329\u232A" },
        { "seqConcat(seqEmpty, seqSingleton(1))", "\u2329\u232A + \u23291\u232A" },
        { "seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), seqEmpty)",
            "\u23291, 2\u232A + \u2329\u232A" },
    };

    public static Stream<Arguments> getUnicodeSeqCases() {
        return Stream.of(UNICODE_SEQ_CASES).map(Arguments::of);
    }

    private static String printWithUnicodeNotation(JTerm term) {
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), services);
        // the printer constructor has just refreshed the notation with the non-unicode default
        lp.getNotationInfo().refresh(services, true, true, false);
        lp.layouter().beginC();
        lp.printTerm(term);
        lp.layouter().end();
        return lp.result();
    }

    @ParameterizedTest(name = "{0}")
    @MethodSource("getUnicodeSeqCases")
    void unicodeSequenceRoundtrip(String termString, String expectedPrinted) {
        JTerm term = io.parseExpression(termString);
        var printed = printWithUnicodeNotation(term);
        assertEquals(expectedPrinted, printed);
        assertEqualModAlpha(term, io.parseExpression(printed));
    }

    @Test
    void unicodeSequenceConcatDoesNotElideEmpty() {
        JTerm concat = io.parseExpression("seqConcat(seqSingleton(1), seqEmpty)");
        assertEquals("\u23291\u232A + \u2329\u232A", printWithUnicodeNotation(concat));
        assertEqualModAlpha(concat, io.parseExpression(printWithUnicodeNotation(concat)));
    }

    @Test
    void unicodeSequenceDistinguishesTermsThatDifferByEmpty() {
        JTerm withEmpty =
            io.parseExpression("seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), seqEmpty)");
        JTerm withoutEmpty =
            io.parseExpression("seqConcat(seqSingleton(1), seqSingleton(2))");
        assertNotEquals(printWithUnicodeNotation(withEmpty),
            printWithUnicodeNotation(withoutEmpty));
    }

    @Test
    void unicodeSequenceDistinguishesAssociativity() {
        JTerm leftAssoc = io.parseExpression(
            "seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), seqSingleton(3))");
        JTerm rightAssoc = io.parseExpression(
            "seqConcat(seqSingleton(1), seqConcat(seqSingleton(2), seqSingleton(3)))");
        assertNotEquals(printWithUnicodeNotation(leftAssoc),
            printWithUnicodeNotation(rightAssoc));
    }

    private void assertEqualModAlpha(JTerm expected, JTerm actual) {
        var value =
            RenamingTermProperty.RENAMING_TERM_PROPERTY.equalsModThisProperty(expected, actual);
        if (!value) {
            System.err.println("Expected: " + expected);
            System.err.println("Actual  : " + actual);
        }
        assertTrue(value, "Expected: " + expected + " but was: " + actual);
    }

    static Services getServices() {
        try {
            URL url = PrettyPrinterRoundtripTest.class.getResource("roundTripTest.key");
            Path keyFile = Paths.get(url.toURI());
            return HelperClassForTests.createServices(keyFile);
        } catch (URISyntaxException e) {
            throw new RuntimeException(e);
        }
    }
}
