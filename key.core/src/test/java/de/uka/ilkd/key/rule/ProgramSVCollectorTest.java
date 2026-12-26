/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.util.HelperClassForTests;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Regression tests for the schema variables collected from program meta constructs.
 */
// The test assumes the loaded Java model is fully initialised (non-null lookups).
@SuppressWarnings("NullAway")
public class ProgramSVCollectorTest {

    /**
     * A static void method call must not require the meta construct's result variable. Collecting
     * it still for a call like {@code a.inc()} made the static method call rule unapplicable and
     * broke the proof of this formula.
     */
    @Test
    public void staticVoidMethodCallCanBeExpanded() throws Exception {
        Path file =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("issues/4078/staticVoidCall.key");
        KeYEnvironment<DefaultUserInterfaceControl> environment =
            KeYEnvironment.load(file, null, null, null);
        try {
            Proof proof =
                Objects.requireNonNull(environment.getLoadedProof(), "the proof must be loaded");
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();
            assertTrue(proof.closed(), "the proof should close, but open goals remain: "
                + proof.openGoals());
        } finally {
            environment.dispose();
        }
    }
}
