/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;

/**
 * Reproducer for issue #992: a location set over the first dimension of a multi-dimensional array
 * ({@code a[*]}) is not recognized as an array when it is indexed again ({@code a[*][*]}), so the
 * assignable clause of a loop invariant cannot refer to all elements of a two-dimensional array.
 */
class Issue992Test {

    @Test
    void multiDimensionalArrayInLoopAssignable() throws Exception {
        Path problem =
            Path.of(
                Objects.requireNonNull(
                    Issue992Test.class.getResource("/testcase/issues/992/problem.key"),
                    "the testcase must be on the classpath").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "a[*][*] should be allowed in the assignable clause of a loop invariant");
    }
}
