/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1253: parsing accessible clauses fails.
 * <p>
 * {@code Test.java} declares a method contract with an {@code accessible} clause and no explicit
 * {@code requires}. Loading it fails with an {@code AssertionError} in
 * {@code TextualTranslator.visitAccessible_clause}: the clause is translated on the class-level
 * path, where {@code methodContract} is {@code null}. An assertion error is not a diagnostic, so
 * the problem is unparseable without any hint about what is wrong.
 */
class Issue1253Test {

    private static Path testcase() throws Exception {
        Path p = Paths.get(Issue1253Test.class.getResource("/testcase/issues/1253").toURI());
        assertTrue(Files.isDirectory(p), "missing testcase directory: " + p);
        return p;
    }

    @Test
    void accessibleClauseLoads() throws Exception {
        Path dir = testcase();
        assertDoesNotThrow(() -> KeYEnvironment.load(dir, null, null, null).dispose());
    }
}
