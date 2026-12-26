/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests that the settings of a problem file apply to its proof only.
 */
public class LoadedProofSettingsTest {

    @Test
    void settingsOfAProblemFileDoNotChangeTheDefaults(@TempDir Path dir) throws Exception {
        // loading a problem changes the default taclet options, which must not reach the user's
        // files
        Assumptions.assumeTrue(PathConfig.DISREGARD_SETTINGS);
        final Path problem = dir.resolve("embedded.key");
        Files.writeString(problem, """
                \\settings {
                    "Strategy" : {
                        "MaximumNumberOfAutomaticApplications" : 99,
                        "options" : {
                            "QUERY_NEW_OPTIONS_KEY" : "QUERY_RESTRICTED",
                            "OSS_OPTIONS_KEY" : "OSS_OFF"
                        }
                    },
                    "SMTSettings" : { "integersMaximum" : 4711 }
                }
                \\predicates { p; }
                \\problem { p -> p }
                """);
        final String defaults = defaultSettings();

        final KeYEnvironment<?> env = KeYEnvironment.load(problem);
        try {
            final ProofSettings embedded =
                Objects.requireNonNull(env.getLoadedProof(), "loaded proof").getSettings();
            final StrategyProperties properties =
                embedded.getStrategySettings().getActiveStrategyProperties();
            assertEquals(99, embedded.getStrategySettings().getMaxSteps());
            assertEquals(StrategyProperties.QUERY_RESTRICTED,
                properties.getProperty(StrategyProperties.QUERY_OPTIONS_KEY));
            assertEquals(StrategyProperties.OSS_OFF,
                properties.getProperty(StrategyProperties.OSS_OPTIONS_KEY));
            assertEquals(4711, embedded.getSMTSettings().getMaxInteger());

            assertEquals(defaults, defaultSettings());
        } finally {
            env.dispose();
        }
    }

    private static String defaultSettings() {
        final Configuration configuration = new Configuration();
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings().writeSettings(configuration);
        ProofSettings.DEFAULT_SETTINGS.getSMTSettings().writeSettings(configuration);
        return configuration.toString();
    }
}
