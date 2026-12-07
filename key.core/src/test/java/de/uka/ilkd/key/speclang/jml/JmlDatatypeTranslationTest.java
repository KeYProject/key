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

/**
 * Locks the end-to-end path of a JML {@code \datatype} declaration whose constructor is used in a
 * {@code \match} inside a contract: the declaration is registered in the initial configuration and
 * the proof obligation is constructible (JMLTK_GAPS §28).
 */
class JmlDatatypeTranslationTest {

    @Test
    void datatypeDeclarationIsRegisteredAndMatchTranslates() throws Exception {
        Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY
                    .resolve("jmltkfeatures/datatype/DatatypeMatch.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            var contracts = env.getProofContracts();
            assertFalse(contracts.isEmpty(), "expected the datatype contract");
            var contract = contracts.getFirst();
            assertNotNull(env.createProof(contract.createProofObl(env.getInitConfig())),
                "the proof obligation of " + contract.getName() + " must be constructible");
            assertNotNull(env.getServices().getNamespaces().functions().lookup(
                new org.key_project.logic.Name("succ")),
                "the datatype constructor succ must be registered as a logic function");
        } finally {
            env.dispose();
        }
    }
}
