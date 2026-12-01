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
 * Reproducer for issue #548: more than one model field declared in one line cannot be parsed.
 */
class Issue548Test {

    @Test
    void multipleModelFieldsInOneDeclaration() throws Exception {
        Path problem = Path.of(
            Issue548Test.class.getResource("/testcase/issues/548/problem.key").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "`//@ model int a, b;` must declare two model fields");
    }
}
