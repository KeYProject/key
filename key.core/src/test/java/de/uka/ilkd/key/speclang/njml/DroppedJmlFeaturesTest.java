/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.Test;

/**
 * Regression tests for JML features that were present in KeY 2.11 but were dropped by the
 * subsequent JML parser refactoring:
 * <ul>
 * <li>program variables (e.g. {@code heap}) in Java-level embedded DL expressions,</li>
 * <li>the two-argument {@code \at(expression, heap)} construct.</li>
 * </ul>
 */
class DroppedJmlFeaturesTest {
    private static Path resource(String name) {
        return HelperClassForTests.TESTCASE_DIRECTORY.resolve("droppedfeatures").resolve(name);
    }

    @Test
    void loadsProgramVariableInEmbeddedDl() throws ProblemLoaderException {
        KeYEnvironment<?> environment = KeYEnvironment.load(resource("ghostheap/GhostHeap.java"));
        try {
            Assertions.assertFalse(environment.getProofContracts().isEmpty(),
                "the ghost heap declaration must not abort specification loading");
        } finally {
            environment.dispose();
        }
    }

    @Test
    void loadsTwoArgumentAt() throws ProblemLoaderException {
        KeYEnvironment<?> environment = KeYEnvironment.load(resource("atheap/AtHeap.java"));
        try {
            Assertions.assertFalse(environment.getProofContracts().isEmpty(),
                "a contract using \\at(expression, heap) must be loaded");
        } finally {
            environment.dispose();
        }
    }

    @Test
    void rejectsNonHeapSecondArgument() {
        Assertions.assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(resource("atheapbad/AtHeapBad.java")));
    }
}
