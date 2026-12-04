/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1459: complex JML storerefs cannot be parsed.
 * <p>
 * In {@code MyObject.java}, the assignable clause {@code assignable values[*].x;} of
 * {@code assignInFieldInArrayElement()} is rejected with
 * {@code Cannot resolve 'values.x'} in {@code Translator.visitPostfixexpr}, while the simpler
 * {@code value.*} of the neighbouring method parses. A storeref into an array element's field
 * therefore cannot be expressed at all.
 */
class Issue1459Test {

    private static Path testcase(String dir) throws Exception {
        Path p = Paths.get(
            Issue1459Test.class.getResource("/testcase/issues/1459/" + dir).toURI());
        assertTrue(Files.isDirectory(p), "missing testcase directory: " + p);
        return p;
    }

    @Test
    void storerefIntoArrayElementFieldParses() throws Exception {
        Path dir = testcase("xyz/janboerman/bachref/minimal/store_ref_multiple_asterisk");
        assertDoesNotThrow(() -> KeYEnvironment.load(dir, null, null, null).dispose());
    }
}
