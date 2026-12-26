/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1718: a ghost statement in a static method may refer to {@code this}.
 * <p>
 * The {@code //@ set this.g = ...} form is already rejected when loading ("Cannot access \"this\"
 * in
 * a static context"), but a ghost variable declaration whose initializer uses {@code this} is
 * accepted. The problem then surfaces only while proving: the auto-mode worker throws a
 * {@code NullPointerException} in {@code TypeConverter} (there is no {@code this} in a static
 * method), leaving an open goal and no diagnostic.
 * <p>
 * A static method has no {@code this}, so the initializer has to be rejected when the problem is
 * loaded, like the {@code set} statement already is.
 */
class Issue1718Test {

    private static Path testcase(String dir) throws Exception {
        Path p = Paths.get(Objects.requireNonNull(Issue1718Test.class.getResource("/" + dir),
            "the testcase directory must be on the classpath").toURI());
        assertTrue(Files.isDirectory(p), "missing testcase directory: " + p);
        return p;
    }

    private static void load(Path dir) throws Exception {
        KeYEnvironment.load(dir, null, null, null).dispose();
    }

    @Test
    void ghostInitializerUsingThisInStaticMethodIsRejected() throws Exception {
        Path dir = testcase("testcase/issues/1718/static");
        assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(dir, null, null, null));
    }

    /**
     * Control: the same ghost declaration in an instance method is meaningful and must keep
     * working.
     */
    @Test
    void ghostInitializerUsingThisInInstanceMethodLoads() {
        assertDoesNotThrow(() -> load(testcase("testcase/issues/1718/instance")));
    }
}
