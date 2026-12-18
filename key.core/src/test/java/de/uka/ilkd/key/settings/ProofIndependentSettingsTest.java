/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests that the proof independent settings survive a restart.
 */
public class ProofIndependentSettingsTest {
    private static final String LAST_USED_PATH = "/some/where";

    /**
     * Stores settings that differ from the defaults. Reading the last used path reports a
     * change.
     */
    private static void storeSettings(Path file) {
        final var settings = new ProofIndependentSettings(file.toFile(), false);
        settings.getGeneralSettings().setLastUsedPath(LAST_USED_PATH);
        settings.getViewSettings().setHideIntermediateProofsteps(true);
        settings.getViewSettings().setShowProofTreeTooltips(false);
        settings.getViewSettings().setShowTacletInfo(true);
        settings.getViewSettings().setProofTreeLinearized(true);
        settings.getViewSettings().setMaxTooltipLines(17);
    }

    @Test
    void storedSettingsAreReadAfterRestart(@TempDir Path dir) throws IOException {
        final Path file = dir.resolve("proofIndependentSettings.json");
        storeSettings(file);
        final String stored = Files.readString(file);

        final var restarted = new ProofIndependentSettings(file.toFile(), false);

        assertEquals(new File(LAST_USED_PATH), restarted.getGeneralSettings().getLastUsedPath());
        assertTrue(restarted.getViewSettings().getHideIntermediateProofsteps());
        assertFalse(restarted.getViewSettings().isShowProofTreeTooltips());
        assertTrue(restarted.getViewSettings().isShowTacletInfo());
        assertTrue(restarted.getViewSettings().isProofTreeLinearized());
        assertEquals(17, restarted.getViewSettings().getMaxTooltipLines());
        assertEquals(stored, Files.readString(file), "reading the settings does not save them");
    }

    @Test
    void disregardedSettingsAreNeitherReadNorWritten(@TempDir Path dir) throws IOException {
        final Path file = dir.resolve("proofIndependentSettings.json");
        storeSettings(file);
        final String stored = Files.readString(file);

        final var settings = new ProofIndependentSettings(file.toFile(), true);
        assertFalse(settings.getViewSettings().getHideIntermediateProofsteps());
        settings.getViewSettings().setProofTreeExpandOSSNodes(true);

        assertEquals(stored, Files.readString(file));
    }
}
