/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.testcase.smt.testgen;

import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.macros.ProofMacro;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.smt.solvertypes.SolverType;
import de.uka.ilkd.key.smt.solvertypes.SolverTypes;
import de.uka.ilkd.key.testcase.HelperClassForTestgenTests;
import de.uka.ilkd.key.testcase.smt.ce.TestCommons;
import de.uka.ilkd.key.testgen.macros.TestGenMacro;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static org.junit.jupiter.api.Assertions.*;
import static org.junit.jupiter.api.Assumptions.assumeFalse;

public class TestTestgen extends TestCommons {
    public static final Path testFile =
        HelperClassForTestgenTests.TESTCASE_DIRECTORY.resolve("smt").resolve("tg");
    private static final String SYSTEM_PROPERTY_SOLVER_PATH = "z3SolverPath";
    private static final Logger LOGGER = LoggerFactory.getLogger(TestTestgen.class);
    private static boolean isInstalled = false;
    private static boolean installChecked = false;

    @BeforeEach
    public void setup() {
        assumeFalse(toolNotInstalled());
    }

    @Override
    public boolean toolNotInstalled() {
        if (!installChecked) {
            isInstalled = getSolverType().isInstalled(true);
            installChecked = true;
            if (!isInstalled) {
                LOGGER.warn("Warning: {} is not installed, tests skipped.",
                    getSolverType().getName());
                LOGGER.warn(
                    "Maybe use JVM system property \"{}\" to define the path to the Z3 command.",
                    SYSTEM_PROPERTY_SOLVER_PATH);
            }
            if (isInstalled && !getSolverType().supportHasBeenChecked()) {
                if (!getSolverType().checkForSupport()) {
                    LOGGER.warn(
                        "Warning: The version of the solver {} "
                            + "used for the following tests may not be supported.",
                        getSolverType().getName());
                }
            }
        }
        return !isInstalled;
    }

    public SolverType getSolverType() {
        SolverType type = SolverTypes.Z3_CE_SOLVER;
        if (type == null) {
            throw new NullPointerException("Z3 counter-example solver is not registered.");
        }
        String solverPathProperty = System.getProperty(SYSTEM_PROPERTY_SOLVER_PATH);
        if (solverPathProperty != null && !solverPathProperty.isEmpty()) {
            type.setSolverCommand(solverPathProperty);
        }
        return type;
    }

    @Test
    public void testMiddle() throws Exception {
        var file = testFile.resolve("middle.key");
        assertTrue(Files.exists(file), "File " + file + " does not exists!");
        KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(file, null, null, null);
        try {
            Proof proof = env.getLoadedProof();
            if (proof == null) {
                throw new NullPointerException("No proof was loaded from " + file + ".");
            }
            final ProofMacro macro = new TestGenMacro();
            macro.applyTo(env.getUi(), proof, proof.openEnabledGoals(), null, null);
            assertEquals(5, proof.openGoals().size());
        } finally {
            env.dispose();
        }
    }

}
