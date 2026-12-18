/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;

/**
 * Reproducer for issue #1212: declaring the same local loop variable in two separate loops causes
 * a "Name already in namespace" error during JML loop-invariant translation.
 */
class Issue1212Test {

    @Test
    void sameLocalNameInTwoLoopsIsAllowed() throws Exception {
        Path problem = Path.of(
            Issue1212Test.class.getResource("/testcase/issues/1212/problem.key").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "Java permits the same local loop variable name in two separate loops");
    }
}
