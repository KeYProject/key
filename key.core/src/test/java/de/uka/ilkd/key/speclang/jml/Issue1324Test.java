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

import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1324: with Java integer semantics, well-formedness of the heap must imply
 * that a primitive field is within its range.
 * <p>
 * All integral Java types are mapped to the single logical sort {@code int}, so the range has to
 * follow from the declared Java type of the field; it is part of the definition of
 * {@code wellFormed(heap)} (see {@code fieldValueInRange*} in {@code heapRules.key}). Each test
 * case proves {@code a.f <= MAX} for one field from {@code a != null} and the implicit
 * {@code wellFormed(heap)} precondition.
 */
class Issue1324Test {

    @ParameterizedTest(name = "{0}")
    @ValueSource(strings = { "mByte", "mShort", "mChar", "mInt", "mLong", "mLocal" })
    @Timeout(180)
    void fieldIsInRangeWhenHeapIsWellFormed(String methodName) throws Exception {
        Path problem = Path.of(
            Issue1324Test.class.getResource("/testcase/issues/1324/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("A");
            Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals(methodName)
                            && pm.getContainerType().equals(type))
                    .findFirst().orElseThrow(
                        () -> new AssertionError("no contract for A::" + methodName));
            ContractPO po = contract.createProofObl(env.getInitConfig());
            Proof proof = env.createProof(po);

            env.getProofControl().startAndWaitForAutoMode(proof);

            assertTrue(proof.closed(),
                () -> "wellFormed(heap) and a != null should imply the upper bound of field "
                    + methodName + " under Java integer semantics; open goals: "
                    + proof.openGoals().size() + " "
                    + (proof.openGoals().isEmpty() ? ""
                            : proof.openGoals().head().sequent()));
        }
    }
}
