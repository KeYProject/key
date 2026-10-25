/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.isabelletranslation;

import java.io.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Properties;
import java.util.stream.Collectors;

import de.uka.ilkd.key.settings.AbstractSettings;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.PathConfig;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Settings object used for Isabelle translation.
 */
@NullMarked
public class IsabelleTranslationSettings extends AbstractSettings {
    private static final Logger LOGGER = LoggerFactory.getLogger(IsabelleTranslationSettings.class);

    /**
     * the file where settings are stored
     */
    protected static final Path SETTINGS_FILE = PathConfig.getSettingsFile("isabelleSettings.json");

    /**
     * The settings instance
     */
    private static @Nullable IsabelleTranslationSettings INSTANCE;

    /**
     * Key to get Isabelle path in JSON
     */
    protected static final String isabellePathKey = "Path";
    /**
     * Key to get translation path in JSON
     */
    protected static final String translationPathKey = "TranslationPath";
    /**
     * Key to get timeout in JSON
     */
    protected static final String timeoutKey = "Timeout";

    /**
     * The Isabelle path
     */
    private Path isabellePath;
    /**
     * The translation path
     */
    private Path translationPath;
    /**
     * The timeout in seconds
     */
    private int timeoutSeconds;

    /**
     * The default path for Isabelle
     */
    private static final Path DEFAULT_ISABELLE_PATH =
        Path.of(System.getProperty("user.home"), "Isabelle2024-RC1");
    /**
     * The default path for translations
     */
    private static final Path DEFAULT_TRANSLATION_PATH = getDefaultTranslationPath();

    private static Path getDefaultTranslationPath() {
        PathConfig.KeyPaths currentPaths = PathConfig.currentPaths;
        if (currentPaths == null) {
            throw new NullPointerException("KeY key paths are not set up.");
        }
        return currentPaths.keyConfigDir.resolve("IsabelleTranslations");
    }

    /**
     * default timeout setting
     */
    private static final int DEFAULT_TIMEOUT_SECONDS = 30;


    private static Configuration getDefaultConfig() {
        Configuration config = new Configuration();
        config.set(isabellePathKey, DEFAULT_ISABELLE_PATH);
        config.set(translationPathKey, DEFAULT_TRANSLATION_PATH);
        config.set(timeoutKey, DEFAULT_TIMEOUT_SECONDS);
        return config;
    }

    /**
     * The {@code readSettings} call and the {@code this::save} method reference operate on
     * {@code this} while the receiver is still under initialization (EISOP initialization check);
     * the {@link Configuration} overrides the defaults assigned just above, and the shutdown
     * hook only ever runs after construction has completed, suppressed with scoped keys.
     */
    @SuppressWarnings({ "nullness:method.invocation.invalid",
        "nullness:methodref.receiver.bound.invalid" })
    private IsabelleTranslationSettings(Configuration load) {
        isabellePath = DEFAULT_ISABELLE_PATH;
        translationPath = DEFAULT_TRANSLATION_PATH;
        readSettings(load);
        Runtime.getRuntime().addShutdownHook(new Thread(this::save));
    }

    /**
     * Returns the instance of this class
     *
     * @return instance of this class
     */
    public static IsabelleTranslationSettings getInstance() {
        if (INSTANCE == null) {
            if (Files.exists(SETTINGS_FILE)) {
                try {
                    LOGGER.info("Load Isabelle settings at {}", SETTINGS_FILE);
                    return INSTANCE =
                        new IsabelleTranslationSettings(Configuration.load(SETTINGS_FILE));
                } catch (IOException e) {
                    LOGGER.error("Could not read {}, resorting to default settings",
                        SETTINGS_FILE, e);
                    return INSTANCE = new IsabelleTranslationSettings(getDefaultConfig());
                }
            }
            LOGGER.info("No settings present, resorting to default Isabelle settings");
            return INSTANCE = new IsabelleTranslationSettings(getDefaultConfig());
        }
        return INSTANCE;
    }

    protected void createSessionFiles() {
        Path sessionRootPath = Path.of(translationPath + "/ROOT");
        InputStream rootStream = getClass().getResourceAsStream("ROOT");
        if (rootStream == null) {
            throw new NullPointerException("Resource 'ROOT' not found.");
        }
        BufferedReader sessionReader =
            new BufferedReader(new InputStreamReader(rootStream));
        String sessionRoot =
            sessionReader.lines().collect(Collectors.joining(System.lineSeparator()));

        Path sessionDocumentPath = Path.of(translationPath + "/document/root.tex");
        InputStream rootTexStream = getClass().getResourceAsStream("root.tex");
        if (rootTexStream == null) {
            throw new NullPointerException("Resource 'root.tex' not found.");
        }
        BufferedReader sessionDocumentReader = new BufferedReader(
            new InputStreamReader(rootTexStream));
        String sessionDocument =
            sessionDocumentReader.lines().collect(Collectors.joining(System.lineSeparator()));

        try {
            Path parent = sessionDocumentPath.getParent();
            if (parent == null) {
                throw new NullPointerException("No parent directory for document file.");
            }
            Files.createDirectories(parent);
            Files.write(sessionRootPath, sessionRoot.getBytes());
            Files.write(sessionDocumentPath, sessionDocument.getBytes());
            LOGGER.info("Created Isabelle session files at: {}", translationPath);
        } catch (IOException e) {
            LOGGER.error("Failed to create ROOT file for Isabelle Translation, because: {}",
                e.toString());
        }
    }

    /**
     * Writes the settings to the JSON file
     */
    public void save() {
        LOGGER.info("Save Isabelle settings to: {}", SETTINGS_FILE.toAbsolutePath());
        try (Writer writer = Files.newBufferedWriter(SETTINGS_FILE)) {
            var config = new Configuration();
            writeSettings(config);
            config.save(writer, "Isabelle settings");
            writer.flush();
        } catch (IOException ex) {
            LOGGER.error("Failed to save Isabelle settings", ex);
        }
    }

    // Legacy Properties-based overload; the Settings interface still requires it. The
    // Configuration-based readSettings is the non-deprecated path.
    @Override
    public void readSettings(Properties props) {
        String isabellePathString = props.getProperty(isabellePathKey);
        if (isabellePathString == null) {
            throw new NullPointerException("Property '" + isabellePathKey + "' not set.");
        }
        isabellePath = Path.of(isabellePathString);
        String translationPathString = props.getProperty(translationPathKey);
        if (translationPathString == null) {
            throw new NullPointerException("Property '" + translationPathKey + "' not set.");
        }
        Path newTranslationPath = Path.of(translationPathString);
        if (!newTranslationPath.equals(translationPath)) {
            translationPath = newTranslationPath;
            createSessionFiles();
        }
        timeoutSeconds = Integer.parseInt(props.getProperty(timeoutKey, "30"));
    }

    // Legacy Properties-based overload; the Settings interface still requires it. The
    // Configuration-based writeSettings is the non-deprecated path.
    @Override
    public void writeSettings(Properties props) {
        props.setProperty(isabellePathKey, isabellePath.toString());
        props.setProperty(translationPathKey, translationPath.toString());
        props.setProperty(timeoutKey, String.valueOf(timeoutSeconds));
    }

    @Override
    public void readSettings(@NonNull Configuration props) {
        if (isabellePath == null || translationPath == null) {
            isabellePath = DEFAULT_ISABELLE_PATH;
            translationPath = DEFAULT_TRANSLATION_PATH;
        }
        isabellePath = Path.of(props.getString(isabellePathKey, isabellePath.toString()));

        Path newTranslationPath =
            Path.of(props.getString(translationPathKey, translationPath.toString()));
        if (!newTranslationPath.equals(translationPath)) {
            translationPath = newTranslationPath;
            createSessionFiles();
        }

        timeoutSeconds = props.getInt(timeoutKey, 30);
    }

    @Override
    public void writeSettings(@NonNull Configuration props) {
        props.set(isabellePathKey, isabellePath.toString());
        props.set(translationPathKey, translationPath.toString());
        props.set(timeoutKey, String.valueOf(timeoutSeconds));
    }

    /**
     * @return
     *         The header used for translation theories. Includes the preamble and Main theory
     *         imports
     */
    public String getHeader() {
        return "theory Translation imports Main KeYTranslations.TranslationPreamble begin";
    }

    public Path getIsabellePath() {
        return isabellePath;
    }

    public Path getTranslationPath() {
        return translationPath;
    }

    public int getTimeout() {
        return this.timeoutSeconds;
    }

    public void setTimeout(int i) {
        timeoutSeconds = i;
    }
}
