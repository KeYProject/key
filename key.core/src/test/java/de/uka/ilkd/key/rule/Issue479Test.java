/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #479: rules containing integer constants cannot be proved.
 * <p>
 * {@code add_literals} matches {@code add(Z(iz), Z(jz))}, but the meta construct {@code #add} can
 * only decode ground number literals: for {@code Z(2(i))} it reaches
 * {@code AbstractTermTransformer.convertToDecimalString} and throws an
 * {@code IndexOutOfBoundsException}, which rule application swallows, so the rule silently
 * produces no goals. The rule must therefore not be applicable to such arguments.
 */
// The test assumes the loaded Java model is fully initialised (non-null lookups).
@SuppressWarnings("NullAway")
class Issue479Test {

    private static Path testcase(String file) throws Exception {
        Path p = Paths.get(Objects
                .requireNonNull(Issue479Test.class.getResource("/testcase/issues/479/" + file),
                    "the testcase file must be on the classpath")
                .toURI());
        assertTrue(Files.isRegularFile(p), "missing testcase file: " + p);
        return p;
    }

    private static boolean addLiteralsApplicable(Path problem) throws Exception {
        KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "the proof must be loaded");
            for (Goal goal : proof.openGoals()) {
                for (TacletApp app : goal.getAllTacletApps(env.getServices())) {
                    if (app.taclet().name().toString().equals("add_literals")) {
                        return true;
                    }
                }
            }
            return false;
        } finally {
            env.dispose();
        }
    }

    @Test
    @Timeout(120)
    void addLiteralsIsNotApplicableToNonGroundLiterals() throws Exception {
        assertFalse(addLiteralsApplicable(testcase("numbers_bug.key")),
            "add_literals must not be applicable to Z(3(i)) = Z(2(i)) + Z(1(i)): #add cannot "
                + "decode a number term that contains a variable");
    }

    @Test
    @Timeout(120)
    void addLiteralsIsStillApplicableToGroundLiterals() throws Exception {
        assertTrue(addLiteralsApplicable(testcase("ground.key")),
            "add_literals must remain applicable to ground literals such as "
                + "Z(3(#)) = Z(2(#)) + Z(1(#))");
    }
}
