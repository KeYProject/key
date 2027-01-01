/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.nio.file.Path;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Verifies that the proof-tree scan counts directly applied taclets and taclets applied inside a
 * OneStepSimplifier protocol.
 */
class ProofRuleScannerTest {
    private static final String KEY_PATTERN = "(builtin:.+|[^:]+|[^:]+:[^:]+:\\d+)";

    @Test
    void countsDirectlyAppliedTaclets() throws Exception {
        Path key = Path.of(Objects.requireNonNull(
            ProofRuleScannerTest.class.getResource("/testcase/rulecoverage/logicTiny.key"))
                .toURI());
        var env = KeYEnvironment.<DefaultUserInterfaceControl>load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof());
            Objects.requireNonNull(env.getProofControl()).startAndWaitForAutoMode(proof);
            Map<String, Integer> counts = ProofRuleScanner.countAppliedRules(proof);
            assertThat(counts).isNotEmpty();
            assertThat(counts.keySet()).anyMatch(k -> !k.startsWith("builtin:"));
            assertThat(counts.keySet()).allMatch(k -> k.matches(KEY_PATTERN));
        } finally {
            env.dispose();
        }
    }

    @Test
    void countsOssProtocolRuleApplications() throws Exception {
        Path key = Path.of(Objects.requireNonNull(
            ProofRuleScannerTest.class.getResource("/testcase/rulecoverage/ossTiny.key")).toURI());
        var env = KeYEnvironment.<DefaultUserInterfaceControl>load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof());
            Objects.requireNonNull(env.getProofControl()).startAndWaitForAutoMode(proof);
            Map<String, Integer> counts = ProofRuleScanner.countAppliedRules(proof);
            assertThat(counts).containsKey("builtin:One Step Simplification");
            assertThat(counts.keySet())
                    .anyMatch(k -> k.startsWith("add_literals:") || k.startsWith("eqClose:"));
        } finally {
            env.dispose();
        }
    }
}
