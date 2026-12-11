/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Reproducer for issue #3155: model method bodies need not be well-founded. A definition such as
 * {@code model int f(int x) { return f(x) + 1; }} introduces the axiom
 * {@code \forall int x; f(x) = f(x) + 1}, which is equivalent to {@code false}. A sound system
 * must reject such a definition (or at least not add it as an axiom).
 */
class Issue3155Test {

    @Test
    @Timeout(180)
    void recursiveModelMethodMustBeRejected() throws Exception {
        Path problem = Path.of(
            Issue3155Test.class.getResource("/testcase/issues/3155/model/problem.key").toURI());
        assertThrows(Throwable.class, () -> KeYEnvironment.load(problem, null, null, null),
            "a recursive model method such as `f(x) { return f(x) + 1; }` introduces the "
                + "inconsistent axiom `f(x) = f(x) + 1`; defining it must be rejected");
    }
}
