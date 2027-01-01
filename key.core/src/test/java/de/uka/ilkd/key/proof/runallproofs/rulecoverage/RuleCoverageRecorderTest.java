/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatCode;

/**
 * Verifies the rule-coverage recorder: opt-in property, fragments written with proof counts and
 * the full rule universe, and tolerance of unwritable fragment directories.
 */
class RuleCoverageRecorderTest {
    private String previousDir;
    private String previousTask;

    @BeforeEach
    void saveSystemProperties() {
        previousDir = System.getProperty(RuleCoverageRecorder.DIR_PROPERTY);
        previousTask = System.getProperty(RuleCoverageRecorder.TASK_PROPERTY);
    }

    @AfterEach
    void restoreSystemProperties() {
        restore(RuleCoverageRecorder.DIR_PROPERTY, previousDir);
        restore(RuleCoverageRecorder.TASK_PROPERTY, previousTask);
    }

    private static void restore(String property, String value) {
        if (value == null) {
            System.clearProperty(property);
        } else {
            System.setProperty(property, value);
        }
    }

    private static Path logicTinyKey() throws Exception {
        return Path.of(Objects.requireNonNull(
            RuleCoverageRecorderTest.class
                    .getResource("/testcase/rulecoverage/logicTiny.key"),
            "logicTiny.key test resource").toURI());
    }

    @Test
    void disabledWritesNothing(@TempDir Path tempDir) throws Exception {
        System.clearProperty(RuleCoverageRecorder.DIR_PROPERTY);
        assertThat(RuleCoverageRecorder.isEnabled()).isFalse();

        Path key = logicTinyKey();
        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);
            RuleCoverageRecorder.record(proof, key);

            System.setProperty(RuleCoverageRecorder.DIR_PROPERTY, " ");
            assertThat(RuleCoverageRecorder.isEnabled()).isFalse();
            RuleCoverageRecorder.record(proof, key);
        } finally {
            env.dispose();
        }
        try (var files = Files.list(tempDir)) {
            assertThat(files.toList()).isEmpty();
        }
    }

    @Test
    void enabledWritesFragmentFromProof(@TempDir Path tempDir) throws Exception {
        System.setProperty(RuleCoverageRecorder.DIR_PROPERTY, tempDir.toString());
        System.setProperty(RuleCoverageRecorder.TASK_PROPERTY, ":key.core:testRuleCoverage");
        assertThat(RuleCoverageRecorder.isEnabled()).isTrue();

        Path key = logicTinyKey();
        KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);

            RuleCoverageRecorder.record(proof, key);
            RuleCoverageRecorder.record(proof, key);

            List<Path> fragments;
            try (var files = Files.list(tempDir)) {
                fragments = files.filter(p -> p.getFileName().toString().endsWith(".json"))
                        .sorted()
                        .toList();
            }
            assertThat(fragments).hasSize(2);

            RuleCoverageFragment fragment = RuleCoverageJson.read(fragments.get(0));
            assertThat(fragment.proofId())
                    .startsWith(":key.core:testRuleCoverage:")
                    .endsWith("logicTiny.key");
            assertThat(fragment.counts()).isNotEmpty();
            assertThat(fragment.universe().keySet()).containsAll(fragment.counts().keySet());
            // Choice-excluded and otherwise unapplied rules remain part of the universe.
            assertThat(fragment.universe().size()).isGreaterThan(fragment.counts().size());
        } finally {
            env.dispose();
        }
    }

    @Test
    void unwritableDirectoryDoesNotThrow(@TempDir Path tempDir) throws Exception {
        Path blocker = Files.writeString(tempDir.resolve("blocker"), "not a directory");
        Path fragmentDir = blocker.resolve("frag");
        System.setProperty(RuleCoverageRecorder.DIR_PROPERTY, fragmentDir.toString());
        System.setProperty(RuleCoverageRecorder.TASK_PROPERTY, ":key.core:testRuleCoverage");

        Path key = logicTinyKey();
        KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);

            assertThatCode(() -> RuleCoverageRecorder.record(proof, key))
                    .doesNotThrowAnyException();
        } finally {
            env.dispose();
        }
    }

    @Test
    void invalidDirectoryPathDoesNotThrow() throws Exception {
        // A NUL character is not a valid path on any platform.
        System.setProperty(RuleCoverageRecorder.DIR_PROPERTY, "bad\u0000dir");
        System.setProperty(RuleCoverageRecorder.TASK_PROPERTY, ":key.core:testRuleCoverage");

        Path key = logicTinyKey();
        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);

            assertThatCode(() -> RuleCoverageRecorder.record(proof, key))
                    .doesNotThrowAnyException();
        } finally {
            env.dispose();
        }
    }
}
