/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.pp;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.equality.RenamingTermProperty;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.Proof;

import org.key_project.logic.Choice;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * @author Mattias Ulbrich
 */

// The printer and the services are created in @BeforeAll; the Initialization Checker
// cannot see the JUnit lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class FinalPrinterTest {

    public static final Choice WITHOUT_FINAL = new Choice("finalFields", "onHeap");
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

    @ParameterizedTest(name = "{0} => {1}")
    @CsvSource(delimiter = ';', textBlock = """
            select<int>(heap, self, C::#f); self.f
            select<int>(heap, self, C::#finf); select<int>(heap, self, C::#finf)
            final<int>(sub, Csub::#finf); sub.finf
            final<int>(sub, C::#finf); sub.(C::finf)
            final<int>(self, C::#finf); self.finf
            final<int>(sub, C::#finf); sub.(C::finf)
            """)
    public void testPPWithFinal(String termString, String expected) throws Exception {
        Proof proof = Objects.requireNonNull(services.getProof(), "no proof in services");
        proof.getSettings().getChoiceSettings()
                .updateWith(List.of(PrettyPrinterRoundtripTest.WITH_FINAL));
        JTerm term = io.parseExpression(termString);
        System.out.println("Original: " + term);
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), services);
        lp.printTerm(term);
        var printed = lp.result();
        assertEquals(expected, printed);
    }

    @ParameterizedTest(name = "{0} => {1}")
    @CsvSource(delimiter = ';', textBlock = """
            final<int>(sub, Csub::#finf); sub.finf
            final<int>(sub, C::#finf); sub.(C::finf)
            final<int>(self, C::#finf); self.finf
            select<int>(heap, self, C::#f); self.f
            select<int>(heap, self, C::#finf); self.finf
            """)
    public void testPPWithoutFinal(String termString, String expected) throws Exception {
        Proof proof = Objects.requireNonNull(services.getProof(), "no proof in services");
        proof.getSettings().getChoiceSettings()
                .updateWith(List.of(PrettyPrinterRoundtripTest.WITHOUT_FINAL));
        JTerm term = io.parseExpression(termString);
        System.out.println("Original: " + term);
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), services);
        lp.printTerm(term);
        var printed = lp.result();
        assertEquals(expected, printed);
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

    private static Services getServices() {
        return PrettyPrinterRoundtripTest.getServices();
    }
}
