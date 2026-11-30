/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;

/**
 * Reproducer for issue #995: the allocate expression in a program modality cannot be parsed.
 */
class Issue995Test {

    @Test
    void allocateExpressionIsParseable() throws Exception {
        Path problem = Path.of(
            Issue995Test.class.getResource("/testcase/issues/995/problem.key").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "`newObject = char[].<allocate>()@char[]` must be parseable in a modality");
    }
}
