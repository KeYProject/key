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
import java.util.Objects;
import java.util.stream.Stream;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.equality.RenamingTermProperty;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Choice;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Pretty printer roundtrip test.
 * <p>
 * Any term that is pretty printed and then parsed again should be equal to the original term.
 *
 * @author Mattias Ulbrich
 */
// The printer and the services are created in @BeforeAll; the Initialization Checker
// cannot see the JUnit lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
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
    // io is released after all tests and never read again
    @SuppressWarnings({ "NullAway", "assignment.type.incompatible" })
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
        Proof proof = Objects.requireNonNull(services.getProof(), "no proof in services");
        proof.getSettings().getChoiceSettings().updateWith(List.of(WITH_FINAL));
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
        Proof proof = Objects.requireNonNull(services.getProof(), "no proof in services");
        proof.getSettings().getChoiceSettings().updateWith(List.of(WITHOUT_FINAL));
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
            Path keyFile =
                Paths.get(Objects.requireNonNull(url, "roundTripTest.key resource").toURI());
            return HelperClassForTests.createServices(keyFile);
        } catch (URISyntaxException e) {
            throw new RuntimeException(e);
        }
    }
}
