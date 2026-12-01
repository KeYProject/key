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

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #81: storing the already present value back into the heap is not recognised
 * as "no change" by the dependency-contract calculus, so the model field {@code mf} cannot be shown
 * unchanged.
 */
class Issue81Test {

    @Test
    @Timeout(180)
    void unchangedStoreKeepsDependencyContract() throws Exception {
        Path problem = Path.of(
            Issue81Test.class.getResource("/testcase/issues/81/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("A");
            Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("m") && pm.getContainerType().equals(type))
                    .findFirst().orElseThrow(() -> new AssertionError("no contract for A::m"));
            ContractPO po = contract.createProofObl(env.getInitConfig());
            Proof proof = env.createProof(po);
            env.getProofControl().startAndWaitForAutoMode(proof);

            assertTrue(proof.closed(),
                "storing the current value must not change the heap, so `mf == \\old(mf)` "
                    + "must be provable; open goals: " + proof.openGoals().size());
        }
    }
}
