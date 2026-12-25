/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.io.IOException;
import java.net.URL;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.equality.RenamingTermProperty;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.util.parsing.BuildingException;

import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvFileSource;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Compares the mixfix-based KeyIO expression path with the ANTLR-based reference on the expression
 * corpus of {@link ExprTest}.
 */
class MixfixKeyIOTest {
    private static KeyIO io;

    private static KeyIO getIo() throws IOException {
        if (io != null) {
            return io;
        }
        Services services = new Services(new JavaProfile());
        services.activateJava(null);
        URL url = MixfixKeyIOTest.class.getResource("/de/uka/ilkd/key/proof/rules/ldt.key");
        Assumptions.assumeTrue(url != null);
        io = new KeyIO(services);
        io.load(url).parseFile().loadDeclarations().loadSndDegreeDeclarations();
        NamespaceBuilder nssb = new NamespaceBuilder(services.getNamespaces());
        nssb.addVariable("aa", "int").addVariable("bb", "int").addVariable("cc", "int")
                .addProgramVariable("int", "x");
        services.getTypeConverter().init();
        return io;
    }

    @ParameterizedTest
    @CsvFileSource(resources = "exprs.txt", delimiter = '^')
    void mixfixMatchesAntlr(String expr) throws Exception {
        Assumptions.assumeFalse(expr.startsWith("#"));
        KeyIO io = getIo();
        JTerm expected;
        try {
            expected = io.parseExpressionWithAntlr(expr);
        } catch (BuildingException e) {
            Assumptions.assumeTrue(false, "ANTLR rejects the expression: " + e.getMessage());
            return;
        }
        JTerm actual = io.parseExpressionWithMixFix(expr);
        assertNotNull(actual);
        assertTrue(
            RenamingTermProperty.RENAMING_TERM_PROPERTY.equalsModThisProperty(expected, actual),
            () -> "expected " + expected + " but got " + actual);
    }

    @Test
    void parsesUserDefinedSyntaxWithoutTildes() throws Exception {
        Services services = new Services(new JavaProfile());
        services.activateJava(null);
        URL url = getClass().getResource("/de/uka/ilkd/key/proof/rules/ldt.key");
        Assumptions.assumeTrue(url != null);
        KeyIO io = new KeyIO(services);
        io.load(url).parseFile().loadDeclarations().loadSndDegreeDeclarations();
        io.load("""
                \\functions {
                   int myExp(int, int) \\syntax _/30 !! _/30;
                   int myadd(int, int) \\syntax _/40 ++ _/40;
                   int mySeqGet(Seq, int) \\syntax _/100 --> _ <--;
                }
                \\problem { true }
                """).parseFile().loadDeclarations().loadSndDegreeDeclarations();
        services.getTypeConverter().init();

        JTerm expected = io.parseExpressionWithAntlr(
            "myExp(myadd(3, 3), myadd(4, mySeqGet(seqEmpty, 3))) > 0");
        JTerm actual =
            io.parseExpressionWithMixFix("3 ++ 3 !! 4 ++ ( seqEmpty --> 3 <-- ) > 0");
        assertTrue(
            RenamingTermProperty.RENAMING_TERM_PROPERTY.equalsModThisProperty(expected, actual),
            () -> "expected " + expected + " but got " + actual);
    }
}
