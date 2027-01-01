/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Date;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.proof.runallproofs.GenerateUnitTestsUtil;
import de.uka.ilkd.key.proof.runallproofs.ProveTest;
import de.uka.ilkd.key.proof.runallproofs.TestResult;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.ForkMode;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.ProofCollectionSettings;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.TestFile;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.TestProperty;
import de.uka.ilkd.key.settings.ProofSettings;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Verifies that both proof runners record exactly one rule-coverage fragment per proved file,
 * including when proof reload is enabled.
 */
class RuleCoverageHookTest {
    private String previousDir;
    private String previousTask;
    private String previousSettings;

    @BeforeEach
    void saveSystemProperties() {
        previousDir = System.getProperty(RuleCoverageRecorder.DIR_PROPERTY);
        previousTask = System.getProperty(RuleCoverageRecorder.TASK_PROPERTY);
        previousSettings = ProofSettings.DEFAULT_SETTINGS.settingsToString();
    }

    @AfterEach
    void restoreSystemProperties() {
        restore(RuleCoverageRecorder.DIR_PROPERTY, previousDir);
        restore(RuleCoverageRecorder.TASK_PROPERTY, previousTask);
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(previousSettings);
    }

    private static void restore(String property, String value) {
        if (value == null) {
            System.clearProperty(property);
        } else {
            System.setProperty(property, value);
        }
    }

    private static Path copyLogicTiny(Path tempDir) throws Exception {
        Path source = Path.of(Objects.requireNonNull(
            RuleCoverageHookTest.class
                    .getResource("/testcase/rulecoverage/logicTiny.key"),
            "logicTiny.key test resource").toURI());
        Path target = tempDir.resolve("logicTiny.key");
        Files.copy(source, target);
        return target;
    }

    private static void assertOneNonEmptyFragment(Path fragmentDir) throws IOException {
        assertThat(fragmentDir).isDirectory();
        List<Path> fragments;
        try (var files = Files.list(fragmentDir)) {
            fragments = files.filter(p -> p.getFileName().toString().endsWith(".json")).toList();
        }
        assertThat(fragments).hasSize(1);
        RuleCoverageFragment fragment = RuleCoverageJson.read(fragments.get(0));
        assertThat(fragment.counts()).isNotEmpty();
    }

    private static final class ExposedProveTest extends ProveTest {
        ExposedProveTest() {
            try {
                globalSettings = GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties");
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
            statisticsFile = "";
            reloadEnabled = true;
        }

        void prove(Path keyFile) throws Exception {
            assertProvability(keyFile.toString());
        }
    }

    @Test
    void proveTestHookRecordsOneFragmentWithReloadEnabled(@TempDir Path tempDir) throws Exception {
        Path fragmentDir = tempDir.resolve("fragments");
        System.setProperty(RuleCoverageRecorder.DIR_PROPERTY, fragmentDir.toString());
        System.setProperty(RuleCoverageRecorder.TASK_PROPERTY, ":key.core:testRuleCoverage");
        Path keyFile = copyLogicTiny(tempDir);

        new ExposedProveTest().prove(keyFile);

        assertOneNonEmptyFragment(fragmentDir);
    }

    @Test
    void testFileHookRecordsOneFragment(@TempDir Path tempDir) throws Exception {
        Path fragmentDir = tempDir.resolve("fragments");
        System.setProperty(RuleCoverageRecorder.DIR_PROPERTY, fragmentDir.toString());
        System.setProperty(RuleCoverageRecorder.TASK_PROPERTY, ":key.core:testRuleCoverage");
        copyLogicTiny(tempDir);

        ProofCollectionSettings settings = new ProofCollectionSettings(new Date());
        settings.setBaseDirectory(tempDir.toString());
        settings.setKeySettings(GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties"));
        settings.setForkMode(ForkMode.NOFORK);
        settings.setReloadEnabled(true);

        TestResult result =
            TestFile.createInstance(TestProperty.PROVABLE, "logicTiny.key", settings).runKey();

        assertThat(result.success()).isTrue();
        assertOneNonEmptyFragment(fragmentDir);
    }
}
