/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow;

import java.io.IOException;
import java.nio.file.Path;

import de.uka.ilkd.key.proof.runallproofs.statistics.ProofStatisticsGateAssertions;
import de.uka.ilkd.key.proof.runallproofs.statistics.ProofStatisticsSuite;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.condition.EnabledIfSystemProperty;

/**
 * Gates the information-flow RunAllProofs statistics against the committed baseline.
 *
 * <p>
 * Run through the {@code testProofStatisticsInfFlow} task, which enables it. The normal
 * {@code test} task skips it because the proof run is a prerequisite.
 */
@EnabledIfSystemProperty(named = "key.proofStatistics.gate", matches = "true")
class ProofStatisticsInfFlowGateTest {

    @Test
    void baselineMatchesRun() throws IOException {
        ProofStatisticsGateAssertions.assertBaselineMatches(ProofStatisticsSuite.INFFLOW,
            Path.of("../key.ui/examples/InformationFlow/build/reports/runallproofs"));
    }
}
