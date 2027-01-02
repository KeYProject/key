/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.FileTime;
import java.util.Objects;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Settings that are not read at startup hold defaults. Saving them would overwrite the stored
 * settings of the user.
 */
public class DisregardedSettingsTest {

    @Test
    void disregardedProofIndependentSettingsAreNotWritten() throws IOException {
        Assumptions.assumeTrue(PathConfig.DISREGARD_SETTINGS);
        final Path file = Objects.requireNonNull(PathConfig.currentPaths,
            "current paths").proofIndependentSettings;
        final FileState before = FileState.of(file);
        ProofIndependentSettings.DEFAULT_INSTANCE.saveSettings();
        before.assertUnchanged(file);
    }

    @Test
    void disregardedProofSettingsAreNotWritten() throws IOException {
        Assumptions.assumeTrue(PathConfig.DISREGARD_SETTINGS);
        final Path file = ProofSettings.PROVER_CONFIG_FILE;
        final FileState before = FileState.of(file);
        ProofSettings.DEFAULT_SETTINGS.saveSettings();
        before.assertUnchanged(file);
    }

    private record FileState(boolean exists, @Nullable FileTime modified,
            byte @Nullable [] content) {
        static FileState of(Path file) throws IOException {
            if (!Files.exists(file)) {
                return new FileState(false, null, null);
            }
            return new FileState(true, Files.getLastModifiedTime(file), Files.readAllBytes(file));
        }

        void assertUnchanged(Path file) throws IOException {
            final FileState now = of(file);
            assertEquals(exists, now.exists, file + " was created");
            assertEquals(modified, now.modified, file + " was written");
            assertArrayEquals(content, now.content, file + " was changed");
        }
    }
}
