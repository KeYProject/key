/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.init.ContractPO;
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #3204: generating the dependency/accessibility proof obligation for a model
 * field with {@code \strictly_nothing} throws a {@code TermCreationException}. The control case
 * with {@code \nothing} works and is kept to pin down the difference.
 */
class Issue3204Test {

    @Test
    void accessibleStrictlyNothingCreatesProofObligation() throws Exception {
        assertAccessibleProofObligation("Test");
    }

    @Test
    void accessibleNothingCreatesProofObligation() throws Exception {
        assertAccessibleProofObligation("TestNothing");
    }

    private static void assertAccessibleProofObligation(String className) throws Exception {
        Path problem = Path.of(
            Issue3204Test.class.getResource("/testcase/issues/3204/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(c -> c.getName().startsWith(className + "[")
                            && c.getName().contains("mfield"))
                    .findFirst().orElseThrow(
                        () -> new AssertionError(
                            "no accessibility contract for " + className + "::mfield"));
            assertTrue(contract.getName().contains("accessible")
                    || contract.getName().contains("Accessible"),
                "expected an accessibility contract, got: " + contract.getName());
            assertDoesNotThrow(() -> {
                ContractPO po = contract.createProofObl(env.getInitConfig());
                env.createProof(po);
            }, "creating the proof obligation for " + className + " must not throw");
        }
    }
}
