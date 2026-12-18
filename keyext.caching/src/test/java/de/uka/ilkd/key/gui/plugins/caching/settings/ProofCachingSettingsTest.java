/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.plugins.caching.settings;

import de.uka.ilkd.key.settings.Configuration;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the defaults and the persistence of the proof caching settings.
 */
public class ProofCachingSettingsTest {

    @Test
    void proofCachingIsEnabledByDefault() {
        final ProofCachingSettings settings = new ProofCachingSettings();
        assertTrue(settings.isActive());
        assertTrue(settings.getEnabled());
    }

    /**
     * A settings file written by an older version has no entry for the toolbar switch.
     */
    @Test
    void proofCachingIsEnabledWithoutStoredValue() {
        final Configuration stored = new Configuration();
        stored.getOrCreateSection("ProofCaching").set("Dispose",
            ProofCachingSettings.DISPOSE_REOPEN);

        final ProofCachingSettings settings = new ProofCachingSettings();
        settings.readSettings(stored);

        assertTrue(settings.isActive());
        assertTrue(settings.getEnabled());
        assertEquals(ProofCachingSettings.DISPOSE_REOPEN, settings.getDispose());
    }

    @Test
    void switchedOffProofCachingIsStored() {
        final ProofCachingSettings settings = new ProofCachingSettings();
        settings.setActive(false);
        final Configuration stored = new Configuration();
        settings.writeSettings(stored);

        final ProofCachingSettings restarted = new ProofCachingSettings();
        restarted.readSettings(stored);

        assertFalse(restarted.isActive());
        assertTrue(restarted.getEnabled());
    }
}
