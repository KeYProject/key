/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1736: soundness issue with observers returning fresh objects.
 * <p>
 * The recovered proof bundle contains a witness for the {@code ensures false} contract of
 * {@code Problem::problem()}. It cuts on {@code Problem::m(heap,self) = Problem::m(heap,self)},
 * applies {@code onlyCreatedObjectsAreObserved} to the observer's result and contradicts it with
 * the {@code \fresh(\result)} postcondition of {@code m}. The rule is applied without any
 * recursion or {@code measured_by} check (see {@code heapRules.key}), so replaying the witness
 * proves {@code false}. The proof must not close.
 */
class Issue1736Test {

    private static Path testcase() throws Exception {
        Path p = Paths.get(Issue1736Test.class.getResource(
            "/testcase/issues/1736/Problem(Problem__problem()).JML normal_behavior operation contract.0.proof")
                .toURI());
        assertTrue(Files.isRegularFile(p), "missing testcase file: " + p);
        return p;
    }

    @Test
    void witnessProofOfFalseMustNotClose() throws Exception {
        KeYEnvironment<?> env = KeYEnvironment.load(testcase(), null, null, null);
        try {
            Proof proof = env.getLoadedProof();
            assertFalse(proof.closed(),
                "the witness derives a contradiction from onlyCreatedObjectsAreObserved and "
                    + "\\fresh, so it must not close");
        } finally {
            env.dispose();
        }
    }
}
