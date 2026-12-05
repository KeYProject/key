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
 * Regression tests for issue #1518: a {@code null} literal in a JML expression must carry the
 * null type, so that model methods and conditionals can be typed.
 */
class Issue1518Test {

    @Test
    void nullArgumentToModelMethodResolves() throws Exception {
        Path problem = Path.of(
            Issue1518Test.class.getResource("/testcase/issues/1518/problem.key").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "multiplicity(null) must resolve to the model method");
    }

    @Test
    void nullBranchOfConditionalResolves() throws Exception {
        Path javaFile = Path.of(Issue1518Test.class
                .getResource("/testcase/issues/1518/ExampleConditional.java").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(javaFile),
            "a null branch of a conditional must take the type of the other branch");
    }
}
