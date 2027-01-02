/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs;

import java.io.IOException;
import java.nio.file.Path;

import de.uka.ilkd.key.proof.runallproofs.statistics.ProofStatisticsGateAssertions;
import de.uka.ilkd.key.proof.runallproofs.statistics.ProofStatisticsSuite;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.condition.EnabledIfSystemProperty;

/**
 * Gates the multi-core RunAllProofs statistics against the committed baseline.
 *
 * <p>
 * Run through the {@code testProofStatisticsMt} task, which enables it. The normal {@code test}
 * task skips it because the proof run is a prerequisite.
 */
@EnabledIfSystemProperty(named = "key.proofStatistics.gate", matches = "true")
class ProofStatisticsMtGateTest {

    private static final Path ROOT =
        Path.of("../key.ui/examples/build/reports/runallproofs");

    @Test
    void mt2wBaselineMatchesRun() throws IOException {
        ProofStatisticsGateAssertions.assertBaselineMatches(ProofStatisticsSuite.MT2W, ROOT);
    }

    @Test
    void mt4wBaselineMatchesRun() throws IOException {
        ProofStatisticsGateAssertions.assertBaselineMatches(ProofStatisticsSuite.MT4W, ROOT);
    }
}
