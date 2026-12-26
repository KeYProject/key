/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.IProgramMethod;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Reproducer for issue #220: nested specification cases are split into separate contracts, so
 * the outer pre/postconditions are lost instead of being conjoined with each nested case.
 */
// The test assumes the loaded Java model is fully initialised (non-null lookups).
@SuppressWarnings("NullAway")
class Issue220Test {

    @Test
    void nestedSpecificationCasesProduceTwoContracts() throws Exception {
        Path problem = Path.of(
            Objects.requireNonNull(
                Issue220Test.class.getResource("/testcase/issues/220/problem.key"),
                "the testcase must be on the classpath").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("A");
            long contracts = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("m")
                            && Objects.equals(pm.getContainerType(), type))
                    .count();
            assertEquals(2, contracts,
                "the two nested specification cases must each inherit the outer "
                    + "requires/ensures clauses, giving two contracts");
        }
    }
}
