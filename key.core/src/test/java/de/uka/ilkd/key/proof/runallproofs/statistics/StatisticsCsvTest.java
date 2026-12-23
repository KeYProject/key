/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;

class StatisticsCsvTest {
    private static final String HEADER = "Name|Total rule apps|Nodes|Branches|"
        + "Overall time (ms)|Automode time (ms)|Closed|Time per step (ms)|"
        + "Total Runtime Memory (kB)";
    private static final String ROW = "examples/a.key|10|5|2|100|80|1|8.0|1000";

    @Test
    void readsRowsAndSkipsHeaderAndSummaryLines(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("runStatistics.csv");
        Files.write(file, List.of(HEADER, ROW, "---SUM---|10|5|2|100|80|1|8.0|1000",
            "---AVG---|10|5|2|100|80|1|8.0|1000"));

        assertThat(StatisticsCsv.read(file)).containsExactly(
            new ProofStatistics("examples/a.key", 10, 5, 2, 100, 80, 1000, true));
    }

    @Test
    void readsHeaderOnlyFileAsEmpty(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("runStatistics.csv");
        Files.write(file, List.of(HEADER));

        assertThat(StatisticsCsv.read(file)).isEmpty();
    }

    @Test
    void collectsOnlyMatchingFiles(@TempDir Path dir) throws IOException {
        Files.write(dir.resolve("runStatistics.csv"), List.of(HEADER, ROW));
        Files.write(dir.resolve("runStatistics_wd.csv"),
            List.of(HEADER, "examples/w.key|20|10|1|50|40|1|4.0|500"));

        assertThat(StatisticsCsv.collect(dir, "runStatistics.csv")).hasSize(1);
        assertThat(StatisticsCsv.collect(dir, "runStatistics_wd.csv")).hasSize(1);
    }

    @Test
    void rejectsSeveralMatchingFiles(@TempDir Path dir) throws IOException {
        Files.createDirectories(dir.resolve("run1"));
        Files.createDirectories(dir.resolve("run2"));
        Files.write(dir.resolve("run1/runStatistics.csv"), List.of(HEADER, ROW));
        Files.write(dir.resolve("run2/runStatistics.csv"), List.of(HEADER, ROW));

        assertThatThrownBy(() -> StatisticsCsv.collect(dir, "runStatistics.csv"))
                .isInstanceOf(IOException.class)
                .hasMessageContaining("expected one statistics file")
                .hasMessageContaining("but found 2");
    }

    @Test
    void reportsMalformedRowWithFileAndLine(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("runStatistics.csv");
        Files.write(file, List.of(HEADER, "examples/a.key|10|5|2|100|80|1|8.0"));

        assertThatThrownBy(() -> StatisticsCsv.read(file)).isInstanceOf(IOException.class)
                .hasMessageContaining(file.toString())
                .hasMessageContaining(":2");
    }

    @Test
    void rejectsMissingDirectory(@TempDir Path dir) {
        assertThatThrownBy(() -> StatisticsCsv.collect(dir.resolve("missing"), "*.csv"))
                .isInstanceOf(IOException.class).hasMessageContaining("missing");
    }
}
