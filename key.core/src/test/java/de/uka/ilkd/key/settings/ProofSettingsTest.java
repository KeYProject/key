/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.FileTime;
import java.time.Instant;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests that the proof settings survive a restart.
 */
public class ProofSettingsTest {
    private static final int MAX_STEPS = 4242;
    private static final long MAX_INTEGER = 4711;
    private static final FileTime LONG_AGO = FileTime.from(Instant.parse("2020-01-01T00:00:00Z"));

    /**
     * Reading the strategy settings reports a change. The SMT settings are read later: a save at
     * that point writes their defaults to the file.
     */
    @Test
    void storedSettingsAreReadAfterRestart(@TempDir Path dir) throws IOException {
        final Path file = dir.resolve("proof-settings.json");
        final ProofSettings settings = ProofSettings.loadFrom(file);
        settings.getStrategySettings().setMaxSteps(MAX_STEPS);
        settings.getSMTSettings().setMaxInteger(MAX_INTEGER);
        final String stored = Files.readString(file);
        Files.setLastModifiedTime(file, LONG_AGO);

        final ProofSettings restarted = ProofSettings.loadFrom(file);

        assertEquals(MAX_STEPS, restarted.getStrategySettings().getMaxSteps());
        assertEquals(MAX_INTEGER, restarted.getSMTSettings().getMaxInteger());
        assertEquals(stored, Files.readString(file));
        assertEquals(LONG_AGO, Files.getLastModifiedTime(file),
            "reading the settings does not save them");
    }

    /**
     * The settings of a proof are a copy. A changed copy is saved to the file of its origin.
     */
    @Test
    void copiedSettingsAreSavedToTheFileOfTheirOrigin(@TempDir Path dir) throws IOException {
        final Path file = dir.resolve("proof-settings.json");
        final ProofSettings settings = ProofSettings.loadFrom(file);
        settings.getStrategySettings().setMaxSteps(MAX_STEPS);

        final ProofSettings copy = new ProofSettings(settings);
        copy.getSMTSettings().setMaxInteger(MAX_INTEGER);

        final ProofSettings restarted = ProofSettings.loadFrom(file);
        assertEquals(MAX_STEPS, restarted.getStrategySettings().getMaxSteps());
        assertEquals(MAX_INTEGER, restarted.getSMTSettings().getMaxInteger());
    }
}
