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
 * Proves the same quantified JML constructs as {@link Issue1577Test}, but with intervals written in
 * the {@code lower <= i && i <= upper} form. Both forms of an interval must be recognised by the
 * rules that turn general comprehensions into bounded sums and that unfold {@code \min}/{@code
 * \max}.
 */
class Issue1577IntervalFormsTest {

    @Test
    @Timeout(300)
    void quantifiedJmlConstructsAreProvable() throws Exception {
        Path problem = Path.of(Issue1577IntervalFormsTest.class
                .getResource("/testcase/issues/1577/intervals/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("Main");
            Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("do_smth")
                            && pm.getContainerType().equals(type))
                    .findFirst().orElseThrow(
                        () -> new AssertionError("no contract for Main::do_smth"));
            ContractPO po = contract.createProofObl(env.getInitConfig());
            Proof proof = env.createProof(po);
            env.getProofControl().startAndWaitForAutoMode(proof);

            assertTrue(proof.closed(),
                "the quantified JML constructs must be provable; open goals: "
                    + proof.openGoals().size());
        }
    }
}
