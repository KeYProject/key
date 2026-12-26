/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.util.List;

import org.junit.jupiter.api.Test;

import static de.uka.ilkd.key.proof.runallproofs.statistics.ProofStatisticsGate.evaluate;
import static org.assertj.core.api.Assertions.assertThat;

class ProofStatisticsGateTest {

    @Test
    void passesWhenStatisticsAreUnchanged() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 100, 50, true)),
            baseline("examples/a.key", 100, 50, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isFalse();
        assertThat(result.regressions()).isEmpty();
        assertThat(result.baselineNodes()).isEqualTo(100);
        assertThat(result.currentNode()).isEqualTo(100);
    }

    @Test
    void failsOnNodeRegression() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 130, 50, true)),
            baseline("examples/a.key", 100, 50, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.regressions()).extracting(ProofStatisticsGate.Regression::metric)
                .contains("Nodes");
    }

    @Test
    void failsOnRuleApplicationRegression() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 100, 80, true)),
            baseline("examples/a.key", 100, 50, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.regressions()).extracting(ProofStatisticsGate.Regression::metric)
                .contains("Rule apps");
    }

    @Test
    void failsWhenBaselineProofIsMissing() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/b.key", 10, 5, true)),
            baseline("examples/a.key", 10, 5, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.missing()).containsExactly("examples/a.key");
    }

    @Test
    void warnsAboutNewProofWithoutFailing() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 10, 5, true), ps("examples/new.key", 10, 5, true)),
            baseline("examples/a.key", 10, 5, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isFalse();
        assertThat(result.added()).containsExactly("examples/new.key");
    }

    @Test
    void failsWhenClosedProofBecomesOpen() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 100, 50, false)),
            baseline("examples/a.key", 100, 50, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.regressions()).extracting(ProofStatisticsGate.Regression::metric)
                .contains("Closed");
    }

    @Test
    void repeatedKeysAreTrackedSeparately() {
        ProofStatisticsBaseline baseline = ProofStatisticsBaseline.empty().withSuite("functional",
            List.of(ps("examples/a.key", 10, 5, true), ps("examples/a.key", 20, 7, true)));

        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 10, 5, true), ps("examples/a.key", 20, 7, true)),
            baseline, GateTolerance.DEFAULT);
        assertThat(result.failed()).isFalse();
        assertThat(result.currentNode()).isEqualTo(30);
        assertThat(result.currentRuleApps()).isEqualTo(12);
    }

    @Test
    void losingOneRepeatedRunIsReportedMissing() {
        ProofStatisticsBaseline baseline = ProofStatisticsBaseline.empty().withSuite("functional",
            List.of(ps("examples/a.key", 10, 5, true), ps("examples/a.key", 20, 7, true)));

        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 10, 5, true)), baseline, GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.missing()).containsExactly("examples/a.key#2");
    }

    @Test
    void failsWithoutCurrentStatistics() {
        ProofStatisticsGate.Result result =
            evaluate("functional", List.of(), emptyBaseline(), GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.errors()).isNotEmpty();
    }

    @Test
    void failsWithoutBaselineEntries() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 1, 1, true)), emptyBaseline(), GateTolerance.DEFAULT);

        assertThat(result.failed()).isTrue();
        assertThat(result.errors()).anyMatch(error -> error.contains("baseline"));
    }

    @Test
    void markdownNamesTheFailingProofAndMetric() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 130, 50, true)),
            baseline("examples/a.key", 100, 50, true), GateTolerance.DEFAULT);

        assertThat(result.toMarkdown()).contains("FAIL", "examples/a.key", "Nodes");
    }

    @Test
    void addedProofsOnlyFailWhenRequested() {
        ProofStatisticsGate.Result result = evaluate("functional",
            List.of(ps("examples/a.key", 10, 5, true), ps("examples/new.key", 10, 5, true)),
            baseline("examples/a.key", 10, 5, true), GateTolerance.DEFAULT);

        assertThat(result.failed()).isFalse();
        assertThat(result.failed(true)).isTrue();
        assertThat(result.toMarkdown(true)).contains("FAIL", "examples/new.key");
    }

    private static ProofStatistics ps(String name, long nodes, long ruleApps, boolean closed) {
        return new ProofStatistics(name, ruleApps, nodes, 1, 10, 8, 100, closed);
    }

    private static ProofStatisticsBaseline baseline(String name, long nodes, long ruleApps,
            boolean closed) {
        return ProofStatisticsBaseline.empty().withSuite("functional",
            List.of(ps(name, nodes, ruleApps, closed)));
    }

    private static ProofStatisticsBaseline emptyBaseline() {
        return ProofStatisticsBaseline.empty();
    }
}
