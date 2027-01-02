/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.taclettranslation.lemma;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.util.HelperClassForTests;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;

/**
 * Regression test for #4129: the schema variables of a taclet lemma obligation stay free
 * variables of the number sort, so the obligation of {@code min_develop_ge} contains terms like
 * {@code Z(iz)} where {@code iz} is a variable and not a numeral literal. The strategy's
 * arithmetic cost features crashed with an {@link IndexOutOfBoundsException} while analysing such
 * goals. An automatic proof attempt on the obligation must terminate (the proof itself stays
 * open; its discharge needs induction) instead of aborting with an exception.
 */
class Issue4129Test {

    @Test
    @Timeout(120)
    void autoModeTerminatesOnMinMaxLemmaObligations() throws Exception {
        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            HelperClassForTests.createKeYEnvironment()) {
            InitConfig initConfig = env.getInitConfig();
            for (String tacletName : new String[] { "min_develop_ge", "max_develop_ge" }) {
                var po = new TacletProofObligationInput(tacletName, initConfig);
                po.readProblem();
                Proof proof = env.createProof(po);
                var starter = new ProofStarter(false);
                starter.init(proof);
                assertDoesNotThrow(() -> starter.start(),
                    "automatic mode must not crash on goals with non-literal number terms in "
                        + tacletName);
                proof.dispose();
            }
        }
    }
}
