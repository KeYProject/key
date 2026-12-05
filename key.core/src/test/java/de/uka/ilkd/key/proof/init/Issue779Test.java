/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Reproducer for issue #779: loading two files that declare the same class merges them instead of
 * reporting the duplicate.
 */
class Issue779Test {

    @Test
    void duplicateClassDeclarationIsRejected() throws Exception {
        Path problem = Path.of(
            Issue779Test.class.getResource("/testcase/issues/779/problem.key").toURI());
        assertThrows(Throwable.class, () -> KeYEnvironment.load(problem, null, null, null),
            "two files declaring class A must be reported as a duplicate declaration");
    }
}
