/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.nio.file.Files;
import java.nio.file.Path;

import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Containment checks of {@link FileAccess#resolveInRoot(Path, String)}: lexical traversal and
 * symlinks must both be resolved before containment is checked.
 */
class FileAccessRootTest {

    @Test
    void relativePathInsideTheRootResolves(@TempDir Path root) throws Exception {
        Files.writeString(root.resolve("Main.java"), "class Main {}");
        Path resolved = FileAccess.resolveInRoot(root, "Main.java");
        assertNotNull(resolved);
        assertEquals(root.resolve("Main.java").toAbsolutePath().normalize(),
            resolved.toAbsolutePath().normalize());
    }

    @Test
    void dotDotEscapeIsRejected(@TempDir Path root) throws Exception {
        Path outside = root.getParent().resolve("outside-" + System.nanoTime() + ".txt");
        Files.writeString(outside, "secret");
        try {
            assertNull(FileAccess.resolveInRoot(root, "../" + outside.getFileName()));
        } finally {
            Files.deleteIfExists(outside);
        }
    }

    @Test
    void absolutePathOutsideTheRootIsRejected(@TempDir Path root, @TempDir Path other)
            throws Exception {
        Path outside = other.resolve("secret.txt");
        Files.writeString(outside, "secret");
        assertNull(FileAccess.resolveInRoot(root, outside.toAbsolutePath().toString()));
    }

    @Test
    void symlinkToAFileOutsideTheRootIsRejected(@TempDir Path root, @TempDir Path other)
            throws Exception {
        Path outside = other.resolve("secret.txt");
        Files.writeString(outside, "secret");
        Path link = root.resolve("link.txt");
        try {
            Files.createSymbolicLink(link, outside);
        } catch (UnsupportedOperationException | java.io.IOException e) {
            Assumptions.assumeTrue(false, "symlinks are not supported here: " + e);
        }
        assertNull(FileAccess.resolveInRoot(root, "link.txt"),
            "a symlink pointing outside the jail must be rejected");
    }

    @Test
    void newFileBelowASymlinkedDirectoryOutsideTheRootIsRejected(@TempDir Path root,
            @TempDir Path other) throws Exception {
        Path linkDir = root.resolve("linkdir");
        try {
            Files.createSymbolicLink(linkDir, other);
        } catch (UnsupportedOperationException | java.io.IOException e) {
            Assumptions.assumeTrue(false, "symlinks are not supported here: " + e);
        }
        assertNull(FileAccess.resolveInRoot(root, "linkdir/new/evil.txt"),
            "creating a file through a symlinked directory must be rejected");
    }

    @Test
    void readTextCompleteKeepsContentBeyondThePromptCharCap(@TempDir Path root) throws Exception {
        var content = "y".repeat(9000) + "END";
        Files.writeString(root.resolve("big.txt"), content);
        assertTrue(FileAccess.readText(root.resolve("big.txt")).contains("[truncated]"),
            "the prompt-embedding reader applies the character cap");
        String full = FileAccess.readTextComplete(root.resolve("big.txt"));
        assertEquals(content, full,
            "the complete reader for the read/grep tools must not apply the char cap");
    }

    @Test
    void danglingSymlinkIsRejected(@TempDir Path root, @TempDir Path other) throws Exception {
        Path target = other.resolve("evil.txt");
        Path link = root.resolve("dangling.txt");
        try {
            Files.createSymbolicLink(link, target);
        } catch (UnsupportedOperationException | java.io.IOException e) {
            Assumptions.assumeTrue(false, "symlinks are not supported here: " + e);
        }
        assertNull(FileAccess.resolveInRoot(root, "dangling.txt"),
            "writing through a dangling symlink must be rejected");
    }
}
