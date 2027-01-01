/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.proofcollection;

import java.nio.file.Path;
import java.util.Date;
import java.util.List;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Verifies that the assembled child JVM command forwards rule-coverage system properties when
 * enabled and omits them when disabled.
 */
class ForkedTestFileRunnerRuleCoverageCommandTest {
    private String previousDir;
    private String previousTask;

    @BeforeEach
    void saveProperties() {
        previousDir = System.getProperty("key.ruleCoverage.dir");
        previousTask = System.getProperty("key.ruleCoverage.task");
    }

    @AfterEach
    void restoreProperties() {
        restore("key.ruleCoverage.dir", previousDir);
        restore("key.ruleCoverage.task", previousTask);
    }

    private static void restore(String property, String value) {
        if (value == null) {
            System.clearProperty(property);
        } else {
            System.setProperty(property, value);
        }
    }

    @Test
    void childCommandForwardsRuleCoverageProperties(@TempDir Path tempDir) throws Exception {
        System.setProperty("key.ruleCoverage.dir", "/fragments");
        System.setProperty("key.ruleCoverage.task", ":key.core.wd:testRunAllWdProofs");
        ProofCollectionSettings settings = new ProofCollectionSettings(new Date());
        String childDir = tempDir.resolve("child").toString();

        List<String> command = ForkedTestFileRunner.childJvmCommand(
            "java", "cp.jar", settings, childDir, "run17");

        assertThat(command).containsSubsequence("-classpath", "cp.jar",
            "-Dkey.ruleCoverage.dir=/fragments",
            "-Dkey.ruleCoverage.task=:key.core.wd:testRunAllWdProofs",
            ForkedTestFileRunner.class.getName(), childDir);
    }

    @Test
    void childCommandOmitsRuleCoverageArgumentsWhenDisabled(@TempDir Path tempDir)
            throws Exception {
        System.clearProperty("key.ruleCoverage.dir");
        System.clearProperty("key.ruleCoverage.task");
        ProofCollectionSettings settings = new ProofCollectionSettings(new Date());

        List<String> command = ForkedTestFileRunner.childJvmCommand("java", "cp.jar", settings,
            tempDir.resolve("child").toString(), "run17");

        assertThat(command).noneMatch(argument -> argument.startsWith("-Dkey.ruleCoverage."));
    }
}
