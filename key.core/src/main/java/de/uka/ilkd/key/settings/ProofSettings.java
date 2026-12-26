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
import java.util.Objects;
import java.util.Properties;

import de.uka.ilkd.key.util.KeYResourceManager;

import org.antlr.v4.runtime.CharStreams;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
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
@NullMarked
public class ProofSettings {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProofSettings.class);

    public static final Path PROVER_CONFIG_FILE =
        Objects.requireNonNull(PathConfig.currentPaths,
            "KeY paths are not initialized").keyConfigDir.resolve("proof-settings.json");

    private static Path getProofSettingsReadPath() {
        var newPathJson = List.of(
            PROVER_CONFIG_FILE,
            Objects.requireNonNull(PathConfig.currentPaths,
                "KeY paths are not initialized").keyConfigDir.resolve("proof-settings.props"),
            Objects.requireNonNull(PathConfig.previousPaths,
                "KeY paths are not initialized").keyConfigDir.resolve("proof-settings.json"),
            Objects.requireNonNull(PathConfig.previousPaths,
                "KeY paths are not initialized").keyConfigDir.resolve("proof-settings.props"));
        return newPathJson.stream()
                .filter(Files::exists)
                .findFirst()
                .orElse(PROVER_CONFIG_FILE);
    }

    public static final @Nullable URL PROVER_CONFIG_FILE_TEMPLATE = KeYResourceManager.getManager()
            .getResourceFile(ProofSettings.class, "default-proof-settings.json");

    public static final ProofSettings DEFAULT_SETTINGS = loadedSettings();


    private static ProofSettings loadedSettings() {
        ProofSettings ps = new ProofSettings();
        ps.loadSettings();
        if (!PathConfig.DISREGARD_SETTINGS) {
            ps.saveChangesTo(PROVER_CONFIG_FILE);
        }
        return ps;
    }

    /**
     * Creates settings stored in the given file and reads them.
     *
     * @param configFile the file the settings are read from and written to
     * @return the settings stored in the file
     */
    static ProofSettings loadFrom(Path configFile) {
        ProofSettings ps = new ProofSettings();
        ps.loadSettings(configFile);
        ps.saveChangesTo(configFile);
        return ps;
    }

    /**
     * The file the settings are saved to, {@code null} if they are not saved. Only the
     * {@link #DEFAULT_SETTINGS} are saved. The settings of a proof are a copy that may contain
     * settings from a problem file.
     */
    private @Nullable Path configFile = null;

    /**
     * all setting objects in the following order: heuristicSettings
     */
    private final List<Settings> settings = new LinkedList<>();

    /**
     * the default listener to settings
     *
     * <p>
     * The listener lambda calls {@link #saveSettings()} on {@code this} while the receiver is
     * still being constructed (EISOP initialization check); safe here because the listener only
     * fires on later property-change events, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    private final PropertyChangeListener listener = e -> saveSettings();

    private final StrategySettings strategySettings = new StrategySettings();
    private final ChoiceSettings choiceSettings = new ChoiceSettings();
    private final ProofDependentSMTSettings smtSettings =
        ProofDependentSMTSettings.getDefaultSettingsData();
    private final NewSMTTranslationSettings newSMTSettings = new NewSMTTranslationSettings();
    private final TermLabelSettings termLabelSettings = new TermLabelSettings();

    private @Nullable Properties lastLoadedProperties = null;
    private @Nullable Configuration lastLoadedConfiguration = null;

    /**
     * create a proof settings object. When you add a new settings object, PLEASE UPDATE THE LIST
     * ABOVE AND USE THOSE CONSTANTS INSTEAD OF USING INTEGERS DIRECTLY
     *
     * <p>
     * The settings registrations operate on {@code this} while the receiver is still under
     * initialization (EISOP initialization check); safe here because each settings object is
     * fully constructed at its declaration, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    private ProofSettings() {
        addSettings(strategySettings);
        addSettings(choiceSettings);
        addSettings(smtSettings);
        addSettings(termLabelSettings);
        addSettings(newSMTSettings);
    }

    /**
     * copy constructor - substitutes .clone() in classes implementing Settings. Changes of the
     * copy are not saved.
     */
    public ProofSettings(ProofSettings toCopy) {
        this();
        Configuration result = new Configuration();
        lastLoadedProperties = toCopy.lastLoadedProperties;
        lastLoadedConfiguration = toCopy.lastLoadedConfiguration;
        for (Settings s : toCopy.settings) {
            s.writeSettings(result);
        }
        for (Settings s : settings) {
            s.readSettings(result);
        }
    }

    /**
     * Saves every change from now on. This is called after the stored settings have been read: a
     * save while reading would write the defaults of the settings that are read later.
     */
    private void saveChangesTo(Path file) {
        configFile = file;
        settings.forEach(s -> s.addPropertyChangeListener(listener));
    }


    // Legacy Properties-based snapshot from a .props/.key load; re-apply to settings added later.
    public void addSettings(Settings settings) {
        this.settings.add(settings);
        if (lastLoadedProperties != null) {
            settings.readSettings(lastLoadedProperties);
        }
        if (lastLoadedConfiguration != null) {
            settings.readSettings(lastLoadedConfiguration);
        }
        if (configFile != null) {
            settings.addPropertyChangeListener(listener);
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
     * Saves the current settings in this dialog into a configuration file. This has no effect on
     * the settings of a proof and on settings that were not read from their file.
     */
    public void saveSettings() {
        final Path file = configFile;
        if (file == null) {
            return;
        }
        try {
            if (!Files.exists(file)) {
                Files.createDirectories(Objects.requireNonNull(file.getParent(),
                    "proof-settings file has no parent directory"));
            }
            try (Writer out = Files.newBufferedWriter(file, StandardCharsets.UTF_8)) {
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
    private void loadSettings() {
        if (PathConfig.DISREGARD_SETTINGS) {
            LOGGER.warn("The settings in {} are *not* read by system property flag {}.",
                PROVER_CONFIG_FILE, PathConfig.DISREGARD_SETTINGS_PROPERTY);
        } else {
            loadSettings(getProofSettingsReadPath());
        }
    }

    private void loadSettings(Path readPath) {
        var readPathName = readPath.getFileName();
        var isOldFormat = readPathName != null && readPathName.toString().endsWith(".props");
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
        }
    }


    /**
     * Used to load Settings from a .key file
     */
    public void loadSettingsFromPropertyString(@Nullable String s) {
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
