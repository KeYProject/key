/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #479: rules containing integer constants cannot be proved.
 * <p>
 * Applying {@code add_literals} to {@code Z(3(i)) = Z(2(i)) + Z(1(i))} aborts: the meta construct
 * {@code MetaAdd} reaches {@code AbstractTermTransformer.convertToDecimalString}, which throws an
 * {@code IndexOutOfBoundsException} on the literal term {@code Z(2(i))}. Since rule application
 * swallows the exception, the rule silently produces no goals instead of an error message, and the
 * proof obligation stays open.
 */
class Issue479Test {

    private static Path testcase() throws Exception {
        Path p = Paths.get(
            Issue479Test.class.getResource("/testcase/issues/479/numbers_bug.key").toURI());
        assertTrue(Files.isRegularFile(p), "missing testcase file: " + p);
        return p;
    }

    @Test
    @Timeout(120)
    void addLiteralsRuleDoesNotAbort() throws Exception {
        KeYEnvironment<?> env = KeYEnvironment.load(testcase(), null, null, null);
        try {
            Proof proof = env.getLoadedProof();
            boolean applied = false;
            for (Goal goal : proof.openGoals()) {
                for (TacletApp app : goal.getAllTacletApps(env.getServices())) {
                    if (!app.taclet().name().toString().equals("add_literals")) {
                        continue;
                    }
                    TacletApp complete = app.tryToInstantiate(
                        env.getServices().getOverlay(goal.getLocalNamespaces()));
                    assertNotNull(complete, "add_literals could not be instantiated");
                    assertTrue(complete.complete(), "add_literals instantiation is incomplete");
                    assertNotNull(goal.apply(complete),
                        "add_literals aborted instead of producing goals");
                    applied = true;
                    break;
                }
                if (applied) {
                    break;
                }
            }
            assertTrue(applied, "no add_literals application found in the initial goal");
        } finally {
            env.dispose();
        }
    }
}
