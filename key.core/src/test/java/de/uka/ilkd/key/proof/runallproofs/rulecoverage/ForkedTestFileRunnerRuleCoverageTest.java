/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.util.List;

import de.uka.ilkd.key.proof.runallproofs.proofcollection.ForkedTestFileRunner;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;

/** Verifies that rule-coverage system properties are forwarded to forked proof JVMs. */
class ForkedTestFileRunnerRuleCoverageTest {

    @Test
    void forwardsRuleCoverageProperties() {
        List<String> args = ForkedTestFileRunner.ruleCoverageArgs("/d", ":key.core:testRAP");
        assertThat(args).isEqualTo(
            List.of("-Dkey.ruleCoverage.dir=/d", "-Dkey.ruleCoverage.task=:key.core:testRAP"));
    }

    @Test
    void nullOrBlankInputsYieldNoArguments() {
        assertThat(ForkedTestFileRunner.ruleCoverageArgs(null, ":key.core:testRAP")).isEmpty();
        assertThat(ForkedTestFileRunner.ruleCoverageArgs("/d", null)).isEmpty();
        assertThat(ForkedTestFileRunner.ruleCoverageArgs(null, null)).isEmpty();
        assertThat(ForkedTestFileRunner.ruleCoverageArgs(" ", ":key.core:testRAP")).isEmpty();
        assertThat(ForkedTestFileRunner.ruleCoverageArgs("/d", " ")).isEmpty();
    }
}
