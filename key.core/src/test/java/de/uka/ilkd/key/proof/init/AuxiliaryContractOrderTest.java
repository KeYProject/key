/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests that the proof obligation of a block or loop contract is the same each time it is created.
 * The hash codes of its program variables differ each time.
 */
class AuxiliaryContractOrderTest {

    /** The number of proof obligations that are compared. */
    private static final int REPETITIONS = 5;

    @ParameterizedTest
    @ValueSource(strings = {
        "AuxiliaryContracts[AuxiliaryContracts::finallyBlock(int)].JML block contract.0",
        "AuxiliaryContracts[AuxiliaryContracts::loopContract(int)].JML normal_behavior loop contract.0" })
    void proofObligationIsTheSameEachTime(String contract) throws Exception {
        final String expected = createProofObligation(contract);
        for (int i = 1; i < REPETITIONS; i++) {
            assertEquals(expected, createProofObligation(contract));
        }
    }

    private static String createProofObligation(String contractName) throws Exception {
        final Path source = Path.of(Objects.requireNonNull(AuxiliaryContractOrderTest.class
                .getResource("/testcase/auxiliaryContractOrder/src")).toURI());
        final KeYEnvironment<?> env = KeYEnvironment.load(source);
        try {
            final Contract contract = Objects.requireNonNull(
                env.getSpecificationRepository().getContractByName(contractName),
                "contract " + contractName);
            return Objects.requireNonNull(
                env.createProof(contract.createProofObl(env.getInitConfig())).root(),
                "proof root").sequent().toString();
        } finally {
            env.dispose();
        }
    }
}
