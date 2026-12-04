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
 * Reproducer for issue #1559: soundness issue with dependency taclets.
 * <p>
 * The witness proves the {@code ensures false} contract of {@code A::problem()} by applying
 * {@code Use Dependency Contract} for the {@code accessible \nothing} clause of {@code A::m()} on
 * two different heaps ({@code heap} and {@code heap[self.f := self.f+1]}) and thereby deriving
 * {@code self.f = self.f + 1}. {@code SameObserverCondition} has no recursion or
 * {@code measured_by} check, so the witness still closes.
 * <p>
 * The stored proof is from 2021 and uses proof-file syntax that current KeY no longer parses
 * ({@code self_51} for a variable created by one-step simplification, {@code A::$f} and
 * {@code int::select}). Only those surface names were normalised to {@code self}, {@code A::#f}
 * and {@code select<int>}; no calculus step was changed.
 */
class Issue1559Test {

    private static Path testcase() throws Exception {
        Path p =
            Paths.get(Issue1559Test.class.getResource("/testcase/issues/1559/proof.proof").toURI());
        assertTrue(Files.isRegularFile(p), "missing testcase file: " + p);
        return p;
    }

    @Test
    void witnessProofOfFalseMustNotClose() throws Exception {
        KeYEnvironment<?> env = KeYEnvironment.load(testcase(), null, null, null);
        try {
            Proof proof = env.getLoadedProof();
            assertFalse(proof.closed(),
                "the witness derives self.f = self.f + 1 from a dependency contract on two "
                    + "different heaps, so it must not close");
        } finally {
            env.dispose();
        }
    }
}
