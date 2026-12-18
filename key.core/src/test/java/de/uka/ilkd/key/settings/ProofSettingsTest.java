/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.io.IOException;
import java.io.StringReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.FileTime;
import java.time.Instant;
import java.util.Map;
import java.util.Properties;

import org.key_project.logic.Name;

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
     * The settings of a proof are a copy of the default settings. They may contain settings from
     * a problem file, which must not become the settings of the user.
     */
    @Test
    void changesOfACopyAreNotSaved(@TempDir Path dir) throws IOException {
        final Path file = dir.resolve("proof-settings.json");
        final ProofSettings settings = ProofSettings.loadFrom(file);
        settings.getStrategySettings().setMaxSteps(MAX_STEPS);
        Files.setLastModifiedTime(file, LONG_AGO);

        final ProofSettings copy = new ProofSettings(new ProofSettings(settings));
        copy.getStrategySettings().setMaxSteps(1);
        copy.getStrategySettings().setStrategy(new Name("SomeStrategy"));
        copy.getChoiceSettings().setDefaultChoices(Map.of("a", "a:b"));
        copy.getSMTSettings().setMaxInteger(MAX_INTEGER);
        copy.getNewSMTSettings().put("key", "value");
        copy.saveSettings();

        assertEquals(LONG_AGO, Files.getLastModifiedTime(file), "the copy was saved");
        assertEquals(MAX_STEPS, settings.getStrategySettings().getMaxSteps());
    }

    /**
     * The settings embedded in a problem file are read into a copy of the default settings.
     */
    @Test
    void readingIntoACopyDoesNotChangeTheFileOfItsOrigin(@TempDir Path dir) throws IOException {
        final Path file = dir.resolve("proof-settings.json");
        final ProofSettings settings = ProofSettings.loadFrom(file);
        settings.getStrategySettings().setMaxSteps(MAX_STEPS);
        final String stored = Files.readString(file);
        final String embedded = "[Strategy]MaximumNumberOfAutomaticApplications=99\n"
            + "[SMTSettings]integersMaximum=" + MAX_INTEGER + "\n";
        final Properties properties = new Properties();
        properties.load(new StringReader(embedded));
        Files.setLastModifiedTime(file, LONG_AGO);

        final ProofSettings fromString = new ProofSettings(settings);
        fromString.loadSettingsFromPropertyString(embedded);
        assertEmbeddedSettings(fromString);

        final ProofSettings fromProperties = new ProofSettings(settings);
        fromProperties.update(properties);
        assertEmbeddedSettings(fromProperties);

        final ProofSettings fromConfiguration = new ProofSettings(settings);
        fromConfiguration.readSettings(fromString.getConfiguration());
        assertEmbeddedSettings(fromConfiguration);

        final ProofSettings fromJson = new ProofSettings(settings);
        fromJson.loadSettingsFromJSONStream(new StringReader(fromString.settingsToString()));
        assertEmbeddedSettings(fromJson);

        assertEquals(stored, Files.readString(file));
        assertEquals(LONG_AGO, Files.getLastModifiedTime(file),
            "copying and reading do not save");
    }

    private static void assertEmbeddedSettings(ProofSettings settings) {
        assertEquals(99, settings.getStrategySettings().getMaxSteps());
        assertEquals(MAX_INTEGER, settings.getSMTSettings().getMaxInteger());
    }

    /** Uses a copy: saving would replace the limit as well. */
    @Test
    void aNegativeStepLimitIsReplacedByTheDefault(@TempDir Path dir) {
        final ProofSettings settings =
            new ProofSettings(ProofSettings.loadFrom(dir.resolve("proof-settings.json")));
        settings.loadSettingsFromPropertyString(
            "[Strategy]MaximumNumberOfAutomaticApplications=-1\n");
        assertEquals(10000, settings.getStrategySettings().getMaxSteps());

        settings.getStrategySettings().setMaxSteps(1);
        final Configuration configuration = new Configuration();
        configuration.getOrCreateSection("Strategy").set("MaximumNumberOfAutomaticApplications",
            -1);
        settings.readSettings(configuration);
        assertEquals(10000, settings.getStrategySettings().getMaxSteps());
    }
}
