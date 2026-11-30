/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow;

import java.nio.file.Path;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.scripts.ProofScriptEngine;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Reproducer for issue #255: the information-flow calculus for loops does not handle early
 * {@code return} statements. The method returns {@code h} while the non-interference contract
 * claims the result depends only on {@code l}; the proof must not close.
 */
class Issue255Test {

    @Test
    @Timeout(180)
    void returningSecretFromLoopMustNotBeVerifiedAsNonInterfering() throws Exception {
        Path problem = Path.of(
            Issue255Test.class.getResource("/testcase/issues/255/problem.key").toURI());
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(problem, null, null, null)) {
            Proof proof = env.getLoadedProof();
            assertNotNull(proof, "the .key file should load a proof obligation");
            KeyAst.ProofScript script = env.getProofScript();
            assertNotNull(script, "expected the infflow-autopilot script");
            new ProofScriptEngine(proof).execute(env.getUi(), script);

            assertFalse(proof.closed(),
                "a loop body returning the secret `h` must not be proved non-interfering; "
                    + "the information-flow calculus does not handle early returns");
        }
    }
}
