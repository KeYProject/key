/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;

class GateToleranceTest {

    private final GateTolerance tolerance = new GateTolerance(0.01, 20, 0.005);

    @Test
    void allowsRelativeOrAbsoluteSlack() {
        assertThat(tolerance.exceedsPerProof(1000, 1020)).isFalse();
        assertThat(tolerance.exceedsPerProof(1000, 1021)).isTrue();
        assertThat(tolerance.exceedsPerProof(12, 32)).isFalse();
        assertThat(tolerance.exceedsPerProof(12, 33)).isTrue();
    }

    @Test
    void totalToleranceIsRelative() {
        assertThat(tolerance.exceedsTotal(100_000, 100_500)).isFalse();
        assertThat(tolerance.exceedsTotal(100_000, 100_501)).isTrue();
    }

    @Test
    void smallerValuesAlwaysPass() {
        assertThat(tolerance.exceedsPerProof(1000, 900)).isFalse();
        assertThat(tolerance.exceedsTotal(100_000, 99_000)).isFalse();
    }
}
