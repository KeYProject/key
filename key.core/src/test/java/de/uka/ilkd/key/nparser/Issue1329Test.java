/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.TacletForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Reproducer for issue #1329: terms that KeY's sequent view pretty-prints must be accepted by the
 * parser again. Sequences are printed with the Unicode operators {@code ⟨...⟩} and {@code ∘},
 * which the KeY grammar does not accept.
 */
class Issue1329Test {

    @Test
    void prettyPrintedSequenceTermsCanBeParsedAgain() {
        Services services = TacletForTests.services().copy(false);
        KeyIO io = new KeyIO(services, services.getNamespaces());

        JTerm singleton = assertDoesNotThrow(() -> io.parseExpression("\u23291\u232A"),
            "the Unicode sequence singleton syntax from the sequent view is not accepted");
        assertEquals(io.parseExpression("seqSingleton(1)"), singleton);

        JTerm concat = assertDoesNotThrow(
            () -> io.parseExpression("\u23291\u232A \u2218 \u2329\u232A"),
            "the Unicode sequence concatenation syntax from the sequent view is not accepted");
        assertEquals(io.parseExpression("seqConcat(seqSingleton(1), seqEmpty)"), concat);
    }
}
