/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.List;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;

class ProofStatisticsBaselineUpdaterTest {
    private static final String HEADER = "Name|Total rule apps|Nodes|Branches|"
        + "Overall time (ms)|Automode time (ms)|Closed|Time per step (ms)|"
        + "Total Runtime Memory (kB)";

    @Test
    void updatesOneSuiteFromRun(@TempDir Path dir) throws IOException {
        Path stats = stats(dir, "runStatistics.csv", "examples/a.key|10|5|2|100|80|1|8.0|1000");
        Path baseline = dir.resolve("baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1, true)))
                .withSuite("wd", List.of(ps("examples/w.key", 2, 2, true)))
                .write(baseline);

        ProofStatisticsBaselineUpdater.update(ProofStatisticsSuite.FUNCTIONAL, stats, baseline,
            false, false);

        ProofStatisticsBaseline updated = ProofStatisticsBaseline.load(baseline);
        assertThat(updated.entries("functional")).singleElement().satisfies(entry -> {
            assertThat(entry.nodes()).isEqualTo(5);
            assertThat(entry.ruleApps()).isEqualTo(10);
        });
        assertThat(updated.entries("wd")).singleElement()
                .extracting(ProofStatisticsBaseline.Entry::nodes).isEqualTo(2L);
    }

    @Test
    void refusesRemovedProofWithoutOption(@TempDir Path dir) throws IOException {
        Path stats = stats(dir, "runStatistics.csv", "examples/b.key|10|5|2|100|80|1|8.0|1000");
        Path baseline = dir.resolve("baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1, true)))
                .write(baseline);

        assertThatThrownBy(() -> ProofStatisticsBaselineUpdater.update(
            ProofStatisticsSuite.FUNCTIONAL, stats, baseline, false, false))
                .isInstanceOf(IOException.class).hasMessageContaining("examples/a.key")
                .hasMessageContaining("--allow-removed");
    }

    @Test
    void acceptsRemovedProofWithOption(@TempDir Path dir) throws IOException {
        Path stats = stats(dir, "runStatistics.csv", "examples/b.key|10|5|2|100|80|1|8.0|1000");
        Path baseline = dir.resolve("baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1, true)))
                .write(baseline);

        ProofStatisticsBaselineUpdater.update(ProofStatisticsSuite.FUNCTIONAL, stats, baseline,
            true, false);

        assertThat(ProofStatisticsBaseline.load(baseline).entries("functional")).extracting(
            ProofStatisticsBaseline.Entry::name)
                .containsExactly("examples/b.key");
    }

    @Test
    void refusesNewlyOpenProofWithoutOption(@TempDir Path dir) throws IOException {
        Path stats = stats(dir, "runStatistics.csv", "examples/a.key|10|5|2|100|80|0|8.0|1000");
        Path baseline = dir.resolve("baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1, true)))
                .write(baseline);

        assertThatThrownBy(() -> ProofStatisticsBaselineUpdater.update(
            ProofStatisticsSuite.FUNCTIONAL, stats, baseline, false, false))
                .isInstanceOf(IOException.class).hasMessageContaining("examples/a.key")
                .hasMessageContaining("--allow-open");
    }

    @Test
    void acceptsNewlyOpenProofWithOption(@TempDir Path dir) throws IOException {
        Path stats = stats(dir, "runStatistics.csv", "examples/a.key|10|5|2|100|80|0|8.0|1000");
        Path baseline = dir.resolve("baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1, true)))
                .write(baseline);

        ProofStatisticsBaselineUpdater.update(ProofStatisticsSuite.FUNCTIONAL, stats, baseline,
            false, true);

        assertThat(ProofStatisticsBaseline.load(baseline).entries("functional")).singleElement()
                .extracting(ProofStatisticsBaseline.Entry::closed).isEqualTo(false);
    }

    @Test
    void allowsProofsThatWereAlreadyOpen(@TempDir Path dir) throws IOException {
        Path stats = stats(dir, "runStatistics.csv", "examples/a.key|10|5|2|100|80|0|8.0|1000");
        Path baseline = dir.resolve("baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1, false)))
                .write(baseline);

        ProofStatisticsBaselineUpdater.update(ProofStatisticsSuite.FUNCTIONAL, stats, baseline,
            false, false);

        assertThat(ProofStatisticsBaseline.load(baseline).entries("functional")).singleElement()
                .extracting(ProofStatisticsBaseline.Entry::nodes).isEqualTo(5L);
    }

    private static Path stats(Path dir, String name, String... rows) throws IOException {
        Path file = dir.resolve(name);
        Files.write(file, Stream.concat(Stream.of(HEADER), Arrays.stream(rows)).toList());
        return dir;
    }

    private static ProofStatistics ps(String name, long nodes, long ruleApps, boolean closed) {
        return new ProofStatistics(name, ruleApps, nodes, 1, 0, 0, 0, closed);
    }
}
