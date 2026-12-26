/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.proof.io.KeYFile;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;

/**
 * Tests that the class path digest of {@link BaseConfigCache} depends on the contents of the class
 * path files.
 */
class BaseConfigCacheTest {

    private static String digest(Path folder, String source) throws Exception {
        Path classes = Files.createDirectories(folder.resolve("classpath").resolve("pk"));
        Files.writeString(classes.resolve("M.java"), source);
        Path problem = Files.writeString(folder.resolve("problem.key"),
            "\\classpath \"classpath\";\n\\problem { true }\n");
        return Objects.requireNonNull(
            BaseConfigCache.computeClasspathDigest(
                new KeYFile("problem", problem, null, JavaProfile.getDefaultInstance())),
            "classpath digest");
    }

    @Test
    void classPathsWithOtherFileContentsHaveOtherDigests(@TempDir Path first,
            @TempDir Path second) throws Exception {
        assertNotEquals(digest(first, "package pk; public class M { int m() { return 1; } }"),
            digest(second, "package pk; public class M { int m() { return 2; } }"));
    }

    @Test
    void classPathsWithTheSameFilesHaveTheSameDigest(@TempDir Path first, @TempDir Path second)
            throws Exception {
        String source = "package pk; public class M { int m() { return 1; } }";
        assertEquals(digest(first, source), digest(second, source));
    }
}
