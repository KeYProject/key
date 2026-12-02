/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Reproducer for issue #592: recursive model field definitions are accepted without a
 * well-foundedness check. The definition of {@code strange} is recursive and can be used to derive
 * {@code false}.
 */
class Issue592Test {

    @Test
    void recursiveModelFieldDefinitionMustBeRejected() throws Exception {
        Path problem = Path.of(
            Issue592Test.class.getResource("/testcase/issues/592/problem.key").toURI());
        assertThrows(Throwable.class, () -> KeYEnvironment.load(problem, null, null, null),
            "the recursive model field definition `strange = ... a.strange + 1` must be rejected");
    }
}
