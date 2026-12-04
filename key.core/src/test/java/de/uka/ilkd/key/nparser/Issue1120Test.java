/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1120: an instance member is accessed from a static method. {@code javac}
 * rejects {@code Test2.java}, but KeY loads it without a diagnostic, silently rewrites the access
 * to {@code this.x} and then fails while proving with a {@code NullPointerException} in
 * {@code TypeConverter} (there is no {@code this} in a static method).
 * <p>
 * A static method has no {@code this}, so the input has to be rejected when the problem is loaded,
 * with a diagnostic that points at the offending access.
 */
class Issue1120Test {

    private static Path testcase(String dir) throws Exception {
        Path p = Paths.get(Issue1120Test.class.getResource("/" + dir).toURI());
        assertTrue(Files.isDirectory(p), "missing testcase directory: " + p);
        return p;
    }

    @Test
    void instanceMemberAccessInStaticMethodIsRejected() throws Exception {
        Path dir = testcase("testcase/issues/1120");
        assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(dir, null, null, null));
    }
}
