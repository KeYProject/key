/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #343: termination proofs of recursive methods with several contracts.
 * <p>
 * {@code Example.neverTerminate()} calls itself unconditionally and declares two total-correctness
 * contracts ({@code requires false} and the implicit {@code requires true}). A termination proof
 * for the satisfiable contract must not close, but the method contract rule combines the contracts
 * of the target and applies the combination, bypassing
 * {@code MethodContractManagement.isContractApplicable}, so the proof of the non-terminating
 * method closes.
 */
class Issue343Test {

    private static Path testcase() throws Exception {
        Path p = Paths.get(Issue343Test.class.getResource("/testcase/issues/343").toURI());
        assertTrue(Files.isDirectory(p), "missing testcase directory: " + p);
        return p;
    }

    @Test
    @Timeout(180)
    void terminationProofOfNonTerminatingMethodStaysOpen() throws Exception {
        KeYEnvironment<?> env = KeYEnvironment.load(testcase(), null, null, null);
        try {
            List<Contract> contracts = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("neverTerminate"))
                    .filter(c -> !c.hasMby())
                    .toList();
            assertFalse(contracts.isEmpty(), "no total-correctness contract for neverTerminate");

            int open = 0;
            for (Contract contract : contracts) {
                Proof proof =
                    env.createProof(contract.createProofObl(env.getInitConfig(), contract));
                proof.getSettings().getStrategySettings().setTimeout(60_000);
                ProofStarter starter = new ProofStarter(false);
                starter.init(proof);
                starter.start();
                if (!proof.closed()) {
                    open++;
                }
            }
            assertTrue(open >= 1, "neverTerminate() does not terminate, so at least one of its "
                + contracts.size() + " termination proofs must stay open, but all closed");
        } finally {
            env.dispose();
        }
    }
}
