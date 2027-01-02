/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;

class StatisticsKeyTest {

    @Test
    void normalizesPortableExamplesSuffix() {
        assertThat(StatisticsKey.normalize("/var/repo/key.ui/examples/heap/A.key"))
                .isEqualTo("examples/heap/A.key");
        assertThat(StatisticsKey.normalize("examples/heap/A.key"))
                .isEqualTo("examples/heap/A.key");
        assertThat(StatisticsKey.normalize("C:\\repo\\key.ui\\examples\\heap\\A.key"))
                .isEqualTo("examples/heap/A.key");
    }

    @Test
    void normalizesTestResourcePrefixes() {
        assertThat(
            StatisticsKey.normalize("/var/repo/key.core/src/test/resources/testcase/foo.key"))
                .isEqualTo("src/test/resources/testcase/foo.key");
        assertThat(StatisticsKey.normalize("/var/repo/key.core/testcase/foo.key"))
                .isEqualTo("testcase/foo.key");
    }

    @Test
    void fallsBackToFileName() {
        assertThat(StatisticsKey.normalize("plain.key")).isEqualTo("plain.key");
        assertThat(StatisticsKey.normalize("/tmp/plain.key")).isEqualTo("plain.key");
    }

    @Test
    void repeatedKeysAreKeptDistinctWithSuffixes() {
        Map<String, ProofStatistics> indexed = StatisticsKey.index(List.of(
            new ProofStatistics("examples/a.key", 10, 5, 1, 100, 80, 1000, true),
            new ProofStatistics("C:\\repo\\examples\\a.key", 20, 7, 2, 50, 40, 500, true)));

        assertThat(indexed).containsOnlyKeys("examples/a.key", "examples/a.key#2");
        assertThat(indexed.get("examples/a.key").totalRuleApps()).isEqualTo(10);
        assertThat(indexed.get("examples/a.key").nodes()).isEqualTo(5);
        assertThat(indexed.get("examples/a.key#2").totalRuleApps()).isEqualTo(20);
        assertThat(indexed.get("examples/a.key#2").nodes()).isEqualTo(7);
    }

    @Test
    void repeatedKeyKeepsItsOwnOpenState() {
        Map<String, ProofStatistics> indexed = StatisticsKey.index(List.of(
            new ProofStatistics("examples/a.key", 1, 1, 1, 0, 0, 0, true),
            new ProofStatistics("examples/a.key", 1, 1, 1, 0, 0, 0, false)));

        assertThat(indexed.get("examples/a.key").closed()).isTrue();
        assertThat(indexed.get("examples/a.key#2").closed()).isFalse();
    }

    @Test
    void returnsKeysInSortedOrder() {
        Map<String, ProofStatistics> merged = StatisticsKey.index(List.of(
            new ProofStatistics("examples/b.key", 1, 1, 1, 0, 0, 0, true),
            new ProofStatistics("examples/a.key", 1, 1, 1, 0, 0, 0, true)));

        assertThat(merged.keySet()).containsExactly("examples/a.key", "examples/b.key");
    }
}
