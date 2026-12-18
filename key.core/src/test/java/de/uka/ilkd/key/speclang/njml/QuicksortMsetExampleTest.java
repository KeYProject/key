/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Ensures that the multiset Quicksort example is accepted by the JML parser and translated into
 * proof obligations.
 */
public class QuicksortMsetExampleTest {

    @Test
    public void loadQuicksortMsetExample() throws Exception {
        Path input = Paths.get("../key.ui/examples/heap/quicksort_mset/Quicksort.java");
        assertTrue(Files.exists(input), "Example not found at " + input.toAbsolutePath());

        KeYEnvironment<?> env = KeYEnvironment.load(input, null, null, null);
        try {
            assertFalse(env.getProofContracts().isEmpty());
            var contract = env.getProofContracts().getFirst();
            var po = contract.createProofObl(env.getInitConfig(), contract);
            assertNotNull(env.createProof(po));
        } finally {
            env.dispose();
        }
    }
}
