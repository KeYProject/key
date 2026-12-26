/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import org.key_project.logic.PosInTerm;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * Regression tests for the optional contract slot of a dependency contract rule application.
 */
class UseDependencyContractAppTest {

    /**
     * The dependency command records the step before it instantiates the contract, so a step can
     * be set on an application whose contract is still missing.
     */
    @Test
    void setStepRetainsMissingContract() {
        PosInOccurrence pio = new PosInOccurrence(
            new SequentFormula(TacletForTests.parseTerm("true")), PosInTerm.getTopLevel(), false);
        UseDependencyContractApp<UseDependencyContractRule> app =
            UseDependencyContractRule.INSTANCE.createApp(pio);

        UseDependencyContractApp<UseDependencyContractRule> withStep =
            assertDoesNotThrow(() -> app.setStep(pio));

        assertNotNull(withStep);
        assertSame(pio, withStep.step());
        assertNull(withStep.getInstantiation());
    }
}
