/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.List;
import java.util.Optional;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * JUnit-facing entry point for the proof-statistics gate.
 *
 * <p>
 * Each module's gate test calls {@link #assertBaselineMatches(ProofStatisticsSuite, Path)}.
 * The statistics root can be overridden with the {@code key.proofStatistics.root} system
 * property (used by the CI job that downloads artifacts), the baseline with
 * {@code key.proofStatistics.baseline}, and the strict/new-proof mode with
 * {@code key.proofStatistics.failOnAdded}.
 */
public final class ProofStatisticsGateAssertions {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(ProofStatisticsGateAssertions.class);

    private ProofStatisticsGateAssertions() {
    }

    /**
     * Asserts that the suite's latest statistics match the committed baseline.
     *
     * @param suite the suite to check
     * @param defaultStatisticsRoot the module-local statistics directory, relative to the
     *        test working directory
     * @throws IOException if a statistics file or the baseline cannot be read
     * @throws AssertionError if the gate fails, carrying the Markdown report
     */
    public static void assertBaselineMatches(ProofStatisticsSuite suite,
            Path defaultStatisticsRoot) throws IOException {
        Path statisticsRoot = Path
                .of(property("key.proofStatistics.root").orElse(defaultStatisticsRoot.toString()));
        Path baselineFile = Path.of(property("key.proofStatistics.baseline")
                .orElse(Path.of("..", "scripts", "proofstatistics", "baseline.csv").toString()));
        boolean failOnAdded =
            Boolean.parseBoolean(property("key.proofStatistics.failOnAdded").orElse("false"));

        List<ProofStatistics> current =
            StatisticsCsv.collect(statisticsRoot, suite.filePattern());
        ProofStatisticsBaseline baseline = ProofStatisticsBaseline.load(baselineFile);
        ProofStatisticsGate.Result result =
            ProofStatisticsGate.evaluate(suite.id(), current, baseline, GateTolerance.DEFAULT);
        String markdown = result.toMarkdown(failOnAdded);

        LOGGER.info(System.lineSeparator() + "{}", markdown);
        appendToStepSummary(markdown);
        if (result.failed(failOnAdded)) {
            throw new AssertionError(markdown);
        }
    }

    private static Optional<String> property(String name) {
        return Optional.ofNullable(System.getProperty(name));
    }

    private static void appendToStepSummary(String markdown) throws IOException {
        String summary = System.getenv("GITHUB_STEP_SUMMARY");
        if (summary != null && !summary.isBlank()) {
            Files.writeString(Path.of(summary), markdown + System.lineSeparator(),
                StandardCharsets.UTF_8, StandardOpenOption.CREATE,
                StandardOpenOption.APPEND);
        }
    }
}
