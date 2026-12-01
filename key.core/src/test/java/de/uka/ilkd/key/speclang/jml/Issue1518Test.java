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
 * Reproducer for issue #1518: passing {@code null} to a model method in a JML invariant causes an
 * assertion failure during method resolution.
 */
class Issue1518Test {

    @Test
    void nullArgumentToModelMethodResolves() throws Exception {
        Path problem = Path.of(
            Issue1518Test.class.getResource("/testcase/issues/1518/problem.key").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "multiplicity(null) must resolve to the model method");
    }
}
