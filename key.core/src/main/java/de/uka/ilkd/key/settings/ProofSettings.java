/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.beans.PropertyChangeListener;
import java.io.*;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedList;
import java.util.List;
import java.util.Properties;

import de.uka.ilkd.key.util.KeYResourceManager;

import org.antlr.v4.runtime.CharStreams;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * This class is used to load and save settings for proofs such as which data type models are used
 * to represent the java types. Which heuristics have to be loaded and so on. The class loads the
 * file proofsettings.config from the place where you started key. If the file is not available
 * standard settings are used. The loaded file has the following structure: <code>
 * // KeY-Configuration file
 * ActiveHeuristics=simplify_prog , simplify
 * MaximumNumberOfHeuristcsApplications=400
 * number  = IntegerLDT.class
 * boolean = BooleanLDT.class
 * </code>
 *
 * @see Properties
 * @see Settings
 */
public class ProofSettings {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProofSettings.class);

    public static final Path PROVER_CONFIG_FILE =
        PathConfig.currentPaths.keyConfigDir.resolve("proof-settings.json");

    private static Path getProofSettingsReadPath() {
        var newPathJson = List.of(
            PROVER_CONFIG_FILE,
            PathConfig.currentPaths.keyConfigDir.resolve("proof-settings.props"),
            PathConfig.previousPaths.keyConfigDir.resolve("proof-settings.json"),
            PathConfig.previousPaths.keyConfigDir.resolve("proof-settings.props"));
        return newPathJson.stream()
                .filter(Files::exists)
                .findFirst()
                .orElse(PROVER_CONFIG_FILE);
    }

    public static final URL PROVER_CONFIG_FILE_TEMPLATE = KeYResourceManager.getManager()
            .getResourceFile(ProofSettings.class, "default-proof-settings.json");

    public static final ProofSettings DEFAULT_SETTINGS = loadedSettings();


    private static ProofSettings loadedSettings() {
        ProofSettings ps = new ProofSettings(PROVER_CONFIG_FILE, PathConfig.DISREGARD_SETTINGS);
        ps.loadSettings();
        return ps;
    }

    /**
     * Creates settings stored in the given file and reads them.
     *
     * @param configFile the file the settings are read from and written to
     * @return the settings stored in the file
     */
    static ProofSettings loadFrom(Path configFile) {
        ProofSettings ps = new ProofSettings(configFile, false);
        ps.loadSettings(configFile);
        return ps;
    }

    /**
     * The file the settings are written to.
     */
    private final Path configFile;

    /**
     * Whether the stored settings are neither read nor written.
     */
    private final boolean disregardSettings;

    /**
     * Whether the stored settings are being read. Reading a setting may report a change. Such a
     * change is not saved: the settings that are read later still hold their defaults.
     */
    private boolean loading;

    /**
     * all setting objects in the following order: heuristicSettings
     */
    private final List<Settings> settings = new LinkedList<>();

    /**
     * the default listener to settings
     */
    private final PropertyChangeListener listener = e -> {
        if (!loading) {
            saveSettings();
        }
    };

    private final StrategySettings strategySettings = new StrategySettings();
    private final ChoiceSettings choiceSettings = new ChoiceSettings();
    private final ProofDependentSMTSettings smtSettings =
        ProofDependentSMTSettings.getDefaultSettingsData();
    private final NewSMTTranslationSettings newSMTSettings = new NewSMTTranslationSettings();
    private final TermLabelSettings termLabelSettings = new TermLabelSettings();

    private Properties lastLoadedProperties = null;
    private Configuration lastLoadedConfiguration = null;

    /**
     * create a proof settings object. When you add a new settings object, PLEASE UPDATE THE LIST
     * ABOVE AND USE THOSE CONSTANTS INSTEAD OF USING INTEGERS DIRECTLY
     */
    private ProofSettings(Path configFile, boolean disregardSettings) {
        this.configFile = configFile;
        this.disregardSettings = disregardSettings;
        addSettings(strategySettings);
        addSettings(choiceSettings);
        addSettings(smtSettings);
        addSettings(termLabelSettings);
        addSettings(newSMTSettings);
    }

    /**
     * copy constructor - substitutes .clone() in classes implementing Settings
     */
    public ProofSettings(ProofSettings toCopy) {
        this(toCopy.configFile, toCopy.disregardSettings);
        Configuration result = new Configuration();
        lastLoadedProperties = toCopy.lastLoadedProperties;
        lastLoadedConfiguration = toCopy.lastLoadedConfiguration;
        for (Settings s : toCopy.settings) {
            s.writeSettings(result);
        }
        // a copy holds the settings of its origin: there is nothing to save
        loading = true;
        try {
            for (Settings s : settings) {
                s.readSettings(result);
            }
        } finally {
            loading = false;
        }
    }


    // Legacy Properties-based snapshot from a .props/.key load; re-apply to settings added later.
    public void addSettings(Settings settings) {
        this.settings.add(settings);
        settings.addPropertyChangeListener(listener);
        if (lastLoadedProperties != null) {
            settings.readSettings(lastLoadedProperties);
        }
        if (lastLoadedConfiguration != null) {
            settings.readSettings(lastLoadedConfiguration);
        }
    }

    /**
     * @deprecated {@link #getConfiguration}
     */
    @Deprecated
    public Properties getProperties() {
        Properties result = new Properties();
        for (Settings s : settings) {
            s.writeSettings(result);
        }
        return result;
    }

    public Configuration getConfiguration() {
        var config = new Configuration();
        for (Settings s : settings) {
            s.writeSettings(config);
        }
        return config;
    }

    /**
     * Used by saveSettings() and settingsToString()
     */
    public void settingsToStream(Writer out) {
        getConfiguration().save(out, null);
    }

    /**
     * Saves the current settings in this dialog into a configuration file.
     */
    public void saveSettings() {
        if (disregardSettings) {
            // the stored settings were not read, saving would overwrite them with defaults
            return;
        }
        try {
            if (!Files.exists(configFile)) {
                Files.createDirectories(configFile.getParent());
            }
            try (Writer out = Files.newBufferedWriter(configFile, StandardCharsets.UTF_8)) {
                settingsToStream(out);
            }
        } catch (IOException e) {
            LOGGER.warn("Could not save proof-settings.", e);
        }
    }

    public String settingsToString() {
        StringWriter out = new StringWriter();
        settingsToStream(out);
        return out.getBuffer().toString();
    }

    public void loadSettingsFromJSONStream(Reader in) throws IOException {
        var config = Configuration.load(CharStreams.fromReader(in));
        readSettings(config);
    }

    public void loadDefaultJSONSettings() {
        if (PROVER_CONFIG_FILE_TEMPLATE == null) {
            LOGGER.warn(
                "default proof-settings file 'default-proof-settings.json' could not be found.");
        } else {
            try (var in = new InputStreamReader(PROVER_CONFIG_FILE_TEMPLATE.openStream())) {
                loadSettingsFromJSONStream(in);
            } catch (IOException e) {
                LOGGER.error("Default proof-settings could not be loaded.", e);
            }
        }
    }

    /**
     * Used by loadSettings() and loadSettingsFromString(...)
     *
     * @deprecated in favour of {@link #loadSettingsFromJSONStream(Reader)}
     */
    @Deprecated
    public void loadSettingsFromPropertyStream(Reader in) {
        Properties props = new Properties();
        try {
            props.load(in);
        } catch (IOException e) {
            LOGGER.warn("Error on loading proof-settings.", e);
        }
        lastLoadedProperties = props;
        lastLoadedConfiguration = null;
        for (Settings s : settings) {
            s.readSettings(props);
        }
    }

    /**
     * Loads the former settings from configuration file.
     */
    public void loadSettings() {
        if (disregardSettings) {
            LOGGER.warn("The settings in {} are *not* read by system property flag {}.",
                configFile, PathConfig.DISREGARD_SETTINGS_PROPERTY);
        } else {
            loadSettings(getProofSettingsReadPath());
        }
    }

    private void loadSettings(Path readPath) {
        var isOldFormat = readPath.getFileName().toString().endsWith(".props");
        loading = true;
        try (var in = Files.newBufferedReader(readPath, StandardCharsets.UTF_8)) {
            LOGGER.info("Load proof dependent settings from file {}", readPath);
            loadDefaultJSONSettings();
            if (isOldFormat) {
                loadSettingsFromPropertyStream(in);
            } else {
                loadSettingsFromJSONStream(in);
            }
        } catch (Exception e) {
            LOGGER.warn("No proof settings could be loaded, using defaults");
        } finally {
            loading = false;
        }
    }


    /**
     * Used to load Settings from a .key file
     */
    public void loadSettingsFromPropertyString(String s) {
        if (s == null) {
            return;
        }
        StringReader reader = new StringReader(s);
        loadSettingsFromPropertyStream(reader);
    }

    /**
     * returns the StrategySettings object
     *
     * @return the StrategySettings object
     */
    public StrategySettings getStrategySettings() {
        return strategySettings;
    }

    /**
     * returns the ChoiceSettings object
     *
     * @return the ChoiceSettings object
     */
    public ChoiceSettings getChoiceSettings() {
        return choiceSettings;
    }

    /**
     * returns the DecisionProcedureSettings object
     *
     * @return the DecisionProcedureSettings object
     */
    public ProofDependentSMTSettings getSMTSettings() {
        return smtSettings;
    }

    public NewSMTTranslationSettings getNewSMTSettings() {
        return newSMTSettings;
    }

    /**
     * Checks if the choice settings are initialized.
     *
     * @return {@code true} settings are initialized, {@code false} settings are not initialized.
     */
    public static boolean isChoiceSettingInitialised() {
        return !DEFAULT_SETTINGS.getChoiceSettings().getChoices().isEmpty();
    }

    /**
     * Update the proof settings according to the entries on the properties.
     *
     * @param props a non-<code>null</code> object with KeY properties.
     */
    // Legacy update path for .key settings sections.
    public void update(Properties props) {
        for (Settings s : settings) {
            s.readSettings(props);
        }
    }


    /**
     * Returns the term label settings from the proof settings.
     *
     * @return the term label settings
     */
    public TermLabelSettings getTermLabelSettings() {
        return termLabelSettings;
    }

    public void readSettings(Configuration c) {
        lastLoadedProperties = null;
        lastLoadedConfiguration = c;
        for (Settings setting : settings)
            setting.readSettings(c);
    }

    /// Returns the current proof settings as a configuration object
    public Configuration asConfiguration() {
        Configuration result = new Configuration();
        for (Settings s : settings) {
            s.writeSettings(result);
        }
        return result;
    }

}
