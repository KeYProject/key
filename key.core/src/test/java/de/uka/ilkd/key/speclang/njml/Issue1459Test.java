/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1459: complex JML store references such as {@code values[*].x} and
 * {@code values[*].*} were rejected by the JML translator.
 * <p>
 * The testcase contains contracts with such store references. Proving the contracts checks that
 * the translated clauses are well formed and that their frame conditions are satisfied by the
 * method bodies.
 */
class Issue1459Test {

    private static final String TESTCASE = "/testcase/issues/1459/MyObject.java";

    @Test
    void contractsWithComplexStoreRefsAreProvable() throws Exception {
        final var resource = Issue1459Test.class.getResource(TESTCASE);
        assertNotNull(resource, "the test case resource must be on the classpath");
        Path file = Paths.get(resource.toURI());
        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            List<String> contractedMethods = new ArrayList<>();
            for (Contract contract : env.getProofContracts()) {
                String method = String.valueOf(contract.getTarget().name());
                contractedMethods.add(method);

                Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
                StrategyProperties properties =
                    proof.getSettings().getStrategySettings().getActiveStrategyProperties();
                // the array traversals are bounded; expand the loops instead of using invariants
                properties.setProperty(StrategyProperties.LOOP_OPTIONS_KEY,
                    StrategyProperties.LOOP_EXPAND);
                ProofStarter starter = new ProofStarter(false);
                starter.init(proof);
                starter.setStrategyProperties(properties);
                starter.start();

                assertTrue(proof.closed(), () -> "contract of " + method + " is not provable, "
                    + proof.openGoals().size() + " goal(s) remain open");
            }
            assertTrue(contractedMethods.contains("MyObject::assignInFieldInArrayElement"),
                contractedMethods.toString());
            assertTrue(contractedMethods.contains("MyObject::assignInField"),
                contractedMethods.toString());
            assertTrue(contractedMethods.contains("MyObject::assignToAllFieldsInArrayElements"),
                contractedMethods.toString());
        }
    }
}
