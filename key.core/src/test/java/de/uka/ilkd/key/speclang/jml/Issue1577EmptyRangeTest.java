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
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Soundness guard for the min/max unfolding rules in {@code epsilon.key}: JML leaves the value of a
 * comprehension over an empty range unspecified, so the rules must not fire there. They used to
 * return the body at the lower bound, which allowed two different empty ranges to be distinguished
 * and even both to be equated with the same unconstrained term.
 */
class Issue1577EmptyRangeTest {

    private static Proof prove(KeYEnvironment<DefaultUserInterfaceControl> env, String method)
            throws Exception {
        KeYJavaType type = env.getJavaInfo().getTypeByClassName("Main");
        Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                .filter(c -> c.getTarget() instanceof IProgramMethod pm
                        && pm.getName().equals(method)
                        && pm.getContainerType().equals(type))
                .findFirst().orElseThrow(
                    () -> new AssertionError("no contract for Main::" + method));
        Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
        env.getProofControl().startAndWaitForAutoMode(proof);
        return proof;
    }

    @Test
    @Timeout(180)
    void emptyRangeMinMaxIsNotEvaluated() throws Exception {
        Path problem = Path.of(Issue1577EmptyRangeTest.class
                .getResource("/testcase/issues/1577/empty/Main.java").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            assertFalse(prove(env, "emptyMin").closed(),
                "the minimum over an empty range must not be evaluated");
            assertFalse(prove(env, "emptyMax").closed(),
                "the maximum over an empty range must not be evaluated");
        }
    }

    @Test
    @Timeout(180)
    void nonEmptyRangeIsStillEvaluated() throws Exception {
        Path problem = Path.of(Issue1577EmptyRangeTest.class
                .getResource("/testcase/issues/1577/empty/Main.java").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            assertTrue(prove(env, "nonEmptyMin").closed(),
                "the minimum over a non-empty range must still be evaluated");
        }
    }
}
