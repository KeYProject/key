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

class ProofStatisticsBaselineTest {

    @Test
    void roundTripsCsvSortedByName(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("nested/baseline.csv");
        ProofStatisticsBaseline.empty()
                .withSuite("functional",
                    List.of(ps("examples/b.key", 20, 10), ps("examples/a.key", 10, 5)))
                .write(file);

        assertThat(Files.readString(file)).contains(
            "Suite|Name|Nodes|Total rule apps|Branches|Closed",
            "functional|examples/a.key|10|5|1|1");

        ProofStatisticsBaseline reloaded = ProofStatisticsBaseline.load(file);
        assertThat(reloaded.entries("functional")).extracting(
            ProofStatisticsBaseline.Entry::name)
                .containsExactly("examples/a.key", "examples/b.key");
        assertThat(reloaded.entries("functional")).first().satisfies(entry -> {
            assertThat(entry.nodes()).isEqualTo(10);
            assertThat(entry.ruleApps()).isEqualTo(5);
            assertThat(entry.closed()).isTrue();
        });
    }

    @Test
    void loadOfMissingFileIsEmpty(@TempDir Path dir) throws IOException {
        assertThat(ProofStatisticsBaseline.load(dir.resolve("missing.csv")).entries("functional"))
                .isEmpty();
    }

    @Test
    void loadOfHeaderOnlyFileIsEmpty(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("baseline.csv");
        Files.writeString(file, "Suite|Name|Nodes|Total rule apps|Branches|Closed\n");

        assertThat(ProofStatisticsBaseline.load(file).entries("functional")).isEmpty();
    }

    @Test
    void updatingOneSuitePreservesTheOthers(@TempDir Path dir) throws IOException {
        ProofStatisticsBaseline baseline = ProofStatisticsBaseline.empty()
                .withSuite("functional", List.of(ps("examples/a.key", 1, 1)))
                .withSuite("wd", List.of(ps("examples/w.key", 2, 2)));
        baseline.write(dir.resolve("baseline.csv"));

        ProofStatisticsBaseline updated = ProofStatisticsBaseline.load(dir.resolve("baseline.csv"))
                .withSuite("wd", List.of(ps("examples/w.key", 3, 3)));

        assertThat(updated.entries("functional")).hasSize(1);
        assertThat(updated.entries("wd")).singleElement().satisfies(entry -> {
            assertThat(entry.nodes()).isEqualTo(3);
            assertThat(entry.ruleApps()).isEqualTo(3);
        });
    }

    @Test
    void rejectsWrongHeader(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("baseline.csv");
        Files.writeString(file, "Version|Name\n");

        assertThatThrownBy(() -> ProofStatisticsBaseline.load(file))
                .isInstanceOf(IOException.class).hasMessageContaining("header");
    }

    @Test
    void reportsMalformedRowWithPath(@TempDir Path dir) throws IOException {
        Path file = dir.resolve("baseline.csv");
        Files.writeString(file, "Suite|Name|Nodes|Total rule apps|Branches|Closed\n"
            + "functional|examples/a.key|1|2|3\n");

        assertThatThrownBy(() -> ProofStatisticsBaseline.load(file))
                .isInstanceOf(IOException.class).hasMessageContaining(file.toString())
                .hasMessageContaining(":2");
    }

    private static ProofStatistics ps(String name, long nodes, long ruleApps) {
        return new ProofStatistics(name, ruleApps, nodes, 1, 0, 0, 0, true);
    }
}
