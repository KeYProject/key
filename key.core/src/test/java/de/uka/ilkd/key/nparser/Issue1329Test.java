/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.pp.NotationInfo;
import de.uka.ilkd.key.rule.TacletForTests;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Issue #1329: terms that KeY's sequent view pretty-prints must be accepted by the parser again.
 * <p>
 * Sequences use the compact {@code ⟨…⟩} literal for {@code seqSingleton}/{@code seqEmpty} and the
 * standard infix {@code +} for {@code seqConcat}. Only a left-associative chain of singletons is
 * printed as the compact comma literal {@code ⟨t1, ..., tn⟩}; every other concatenation keeps the
 * infix form, so distinct terms stay distinguishable. For operands of sort {@code Seq} the parser
 * resolves {@code +} to {@code seqConcat}, so the printed forms can be read back.
 */
class Issue1329Test {

    private static Services services;
    private static KeyIO io;

    @BeforeAll
    static void setUp() {
        services = TacletForTests.services().copy(false);
        io = new KeyIO(services, services.getNamespaces());
    }

    private static String printWithUnicodeNotation(JTerm term) {
        LogicPrinter printer = LogicPrinter.purePrinter(new NotationInfo(), services);
        printer.getNotationInfo().refresh(services, true, true, false);
        printer.layouter().beginC();
        printer.printTerm(term);
        printer.layouter().end();
        return printer.result();
    }

    @Test
    void sequenceConcatWithEmptyIsNotElided() {
        JTerm concat = io.parseExpression("seqConcat(seqSingleton(1), seqEmpty)");
        assertEquals("\u23291\u232A + \u2329\u232A", printWithUnicodeNotation(concat));
    }

    @Test
    void leftAssociativeSingletonChainIsPrintedAsCompactLiteral() {
        assertEquals("\u23291, 2\u232A", printWithUnicodeNotation(
            io.parseExpression("seqConcat(seqSingleton(1), seqSingleton(2))")));
        assertEquals("\u23291, 2, 3\u232A", printWithUnicodeNotation(
            io.parseExpression(
                "seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), seqSingleton(3))")));
    }

    @Test
    void rightAssociativeSingletonChainKeepsInfixForm() {
        assertEquals("\u23291\u232A + \u23292, 3\u232A", printWithUnicodeNotation(
            io.parseExpression(
                "seqConcat(seqSingleton(1), seqConcat(seqSingleton(2), seqSingleton(3)))")));
    }

    @Test
    void sequenceLiteralsAreParseable() {
        assertEquals(io.parseExpression("seqEmpty"), io.parseExpression("\u2329\u232A"));
        assertEquals(io.parseExpression("seqSingleton(1)"), io.parseExpression("\u23291\u232A"));
        assertEquals(io.parseExpression("seqSingleton(seqSingleton(1))"),
            io.parseExpression("\u2329\u23291\u232A\u232A"));
    }

    @Test
    void commaSeparatedSequenceLiteralsAreParseable() {
        assertEquals(
            io.parseExpression(
                "seqConcat(seqConcat(seqSingleton(1), seqSingleton(2)), seqSingleton(3))"),
            io.parseExpression("\u23291, 2, 3\u232A"));
    }

    @Test
    void plusIsResolvedToSeqConcat() {
        assertEquals(io.parseExpression("seqConcat(seqSingleton(1), seqSingleton(2))"),
            io.parseExpression("seqSingleton(1) + seqSingleton(2)"));
    }
}
