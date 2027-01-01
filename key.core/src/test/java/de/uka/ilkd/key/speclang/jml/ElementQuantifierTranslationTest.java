/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks that contracts using JMLtk element quantifiers
 * ({@code (\forall int e : a; ...)}, {@code (\exists int i : 0..n; ...)}) load and translate
 * end-to-end: the front-end desugars them into KeY's classic index form (JMLTK_GAPS §26).
 */
class ElementQuantifierTranslationTest {

    @Test
    void contractsWithElementQuantifiersTranslateAndBuildProofObligations() throws Exception {
        Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY
                    .resolve("jmltkfeatures/elementquantifier/ElementQuantifier.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            var contracts = env.getProofContracts();
            assertFalse(contracts.isEmpty(), "expected the three element-quantifier contracts");
            StringBuilder text = new StringBuilder();
            for (var contract : contracts) {
                text.append(contract.getPlainText(env.getServices())).append('\n');
                assertNotNull(
                    env.createProof(contract.createProofObl(env.getInitConfig())),
                    "the proof obligation of " + contract.getName() + " must be constructible");
            }

            String printed = text.toString();
            assertTrue(printed.contains("_i"),
                "the array domain must be rewritten to the desugared index _i, but got:\n"
                    + printed);
            assertFalse(printed.contains(" e : a"),
                "the element-domain syntax must not survive the front-end, but got:\n" + printed);
        } finally {
            env.dispose();
        }
    }
}
