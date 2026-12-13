/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.ContractPO;
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;

/**
 * Reproducer for issue #1044: proving the constructor of a non-static inner class causes an
 * {@link AssertionError} while executing {@code new Outer.Inner()}.
 */
// The test assumes the loaded Java model is fully initialised (non-null lookups).
@SuppressWarnings("NullAway")
class Issue1044Test {

    @Test
    @Timeout(180)
    void innerClassConstructorCanBeProved() throws Exception {
        Path problem = Path.of(
            Issue1044Test.class.getResource("/testcase/issues/1044/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("InnerClasses.Innerst");
            Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.isConstructor() && pm.getContainerType().equals(type))
                    .findFirst().orElseThrow(
                        () -> new AssertionError("no constructor contract for Innerst"));
            ContractPO po = contract.createProofObl(env.getInitConfig());
            Proof proof = env.createProof(po);
            assertDoesNotThrow(() -> env.getProofControl().startAndWaitForAutoMode(proof),
                "proving the inner-class constructor must not throw an AssertionError");
        }
    }
}
