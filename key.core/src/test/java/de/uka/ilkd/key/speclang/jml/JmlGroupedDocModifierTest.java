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
 * Locks that a field keeps its JML modifier when the modifier comment is grouped with a preceding
 * class-level comment (jmltk#164). Without the modifier the field is not specification-visible and
 * the contract cannot be translated, so a successful load is the assertion.
 */
class JmlGroupedDocModifierTest {

    @Test
    void groupedCommentKeepsTheFieldModifier() throws Exception {
        Path javaFile = HelperClassForTests.TESTCASE_DIRECTORY
                .resolve("jmltkfeatures/groupedmodifier/GroupedSpecPublic.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            assertFalse(env.getProofContracts().isEmpty(), "expected the field contract");
            for (var contract : env.getProofContracts()) {
                assertNotNull(env.createProof(contract.createProofObl(env.getInitConfig())),
                    "the proof obligation of " + contract.getName() + " must be constructible");
            }
        } finally {
            env.dispose();
        }
    }
}
