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
 * Gates the functional RunAllProofs statistics against the committed baseline.
 *
 * <p>
 * Run through the {@code testProofStatisticsFunctional} task, which enables it. The normal
 * {@code test} task skips it because the proof run is a prerequisite.
 */
@EnabledIfSystemProperty(named = "key.proofStatistics.gate", matches = "true")
class ProofStatisticsFunctionalGateTest {

    @Test
    void baselineMatchesRun() throws IOException {
        ProofStatisticsGateAssertions.assertBaselineMatches(ProofStatisticsSuite.FUNCTIONAL,
            Path.of("../key.ui/examples/build/reports/runallproofs"));
    }
}
