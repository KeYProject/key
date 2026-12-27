/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.core.fx;

import java.io.BufferedWriter;
import java.io.File;
import java.io.IOException;
import java.io.OutputStreamWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Properties;
import java.util.concurrent.Callable;
import java.util.prefs.Preferences;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.gui.fx.ExampleChooserF;
import de.uka.ilkd.key.gui.fx.MainApplication;
import de.uka.ilkd.key.gui.fx.MainWindowF;
import de.uka.ilkd.key.gui.fx.notification.ProofStatisticsDialogF;
import de.uka.ilkd.key.gui.fx.theme.ThemeManager;
import de.uka.ilkd.key.macros.ProofMacro;
import de.uka.ilkd.key.macros.SkipMacro;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.AutoSaver;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.proof.io.RuleSourceFactory;
import de.uka.ilkd.key.prover.impl.ParallelProver;
import de.uka.ilkd.key.scripts.ProofScriptEngine;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.PathConfig;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.util.Debug;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.util.reflection.ClassLoaderUtil;

import ch.qos.logback.classic.filter.ThresholdFilter;
import ch.qos.logback.classic.spi.ILoggingEvent;
import ch.qos.logback.core.Appender;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import picocli.CommandLine;
import picocli.CommandLine.Option;
import picocli.CommandLine.Parameters;

/**
 * The main entry point of the JavaFX user interface (key.ui.fx), counter-part of
 * {@code de.uka.ilkd.key.core.Main} in the Swing module {@code key.ui}. It mirrors the Swing
 * command-line interface, supports headless auto proving ({@code --auto}, {@code --auto-loadonly})
 * and passes startup files / options to the interactive JavaFX window.
 */
public final class MainEx implements Callable<Integer> {
    private static final Logger LOGGER = LoggerFactory.getLogger(MainEx.class);

    private static List<Path> startupFiles = List.of();
    private static boolean startupLoadRecent;
    private static boolean startupShowExamples;
    private static int startupAutoSaveSteps;

    @Option(names = "--K-help", description = "display help for technical/debug parameters")
    private boolean showKHelp = false;

    @Option(names = "--show-properties", description = "list all Java properties and exit")
    private boolean showProperties = false;

    @Option(names = "--auto",
        description = "start automatic prove procedure after initialisation without GUI")
    private boolean auto = false;

    @Option(names = "--last",
        description = "flag whether recent loaded file should be loaded on startup")
    private boolean loadRecentFile = false;

    @Option(names = "--auto-loadonly",
        description = "load files automatically without proving (for testing)")
    private boolean autoLoadOnly = false;

    @Option(names = "--autosave", paramLabel = "number",
        description = "save intermediate proof states each n proof steps to a temporary location (default: 0 = off)",
        defaultValue = "0")
    private int autoSaveSteps = 0;

    @Option(names = "--threads", paramLabel = "INT",
        description = "run automatic proof search on the multi-core prover with INT worker threads "
            + "(>= 1, capped at the available processors). Omit for the single-core prover. "
            + "The single-core-only features (proof caching, slicing, merge rule) are off under "
            + "multi-worker runs (more than one worker); note that proof caching and slicing do "
            + "not record parallel runs even with a single worker.")
    private int proverThreads = 0;

    @Deprecated(since = "2.13.0")
    @Option(names = "--experimental", description = "switch experimental features on")
    private boolean experimental = false;

    @Option(names = "--no-pruning-closed",
        description = "disables pruning and goal back in closed branches (saves memory)")
    private boolean noPruningClosed = false;

    @Option(names = "--keep-fileRepos", description = "disables the automatic deletion of temporary"
        + "directories of file repos (for debugging)")
    private boolean keepFileRepos = false;

    @Option(names = "--debug", description = "start KeY in debug mode")
    private boolean debug = false;

    @Option(names = "--clear-prefs", description = "clear the GUI preferences")
    private boolean clearPrefs = false;

    @Option(names = "--macro", paramLabel = "STRING", description = "apply automatic proof macro")
    private @Nullable String macro = null;

    @Option(names = "--no-jmlspecs", description = "disable parsing JML specifications")
    private boolean noJmlSpecs = false;

    @Option(names = "--tacletDir",
        description = "load base taclets from a directory, not from internal structures",
        paramLabel = "FOLDER")
    private @Nullable Path tacletDir = null;

    @Option(names = "--examples", paramLabel = "FOLDER",
        description = "load the directory containing the example files on startup")
    private @Nullable String examplesFolder = null;

    @Option(names = "--save-all",
        description = "save all selected contracts for automatic execution")
    private boolean saveAllContracts = false;

    @Option(names = "--timeout", paramLabel = "INT",
        description = "timeout for each automatic proof of a problem in ms (default: -1, i.e., no timeout)")
    private int timeout = -1;

    @Option(names = { "--verbose", "-v" }, arity = "*", defaultValue = "2")
    private int verbosity = 2;

    @Parameters(arity = "*")
    private List<Path> inputFiles = new ArrayList<>();

    public static void main(String[] args) {
        Locale.setDefault(Locale.US);
        System.setProperty("apple.laf.useScreenMenuBar", "true");
        int exitCode = new CommandLine(new MainEx()).execute(args);
        System.exit(exitCode);
    }

    /** Consumes startup files passed on the command line for the interactive window. */
    public static List<Path> consumeStartupFiles() {
        List<Path> result = startupFiles;
        startupFiles = List.of();
        return result;
    }

    /** Consumes whether the most recent file should be opened on startup. */
    public static boolean consumeStartupLoadRecent() {
        boolean result = startupLoadRecent;
        startupLoadRecent = false;
        return result;
    }

    /** Consumes whether the example chooser should be shown on startup. */
    public static boolean consumeStartupShowExamples() {
        boolean result = startupShowExamples;
        startupShowExamples = false;
        return result;
    }

    /** Consumes a command-line auto-save period override (0 when none was given). */
    public static int consumeStartupAutoSaveSteps() {
        int result = startupAutoSaveSteps;
        startupAutoSaveSteps = 0;
        return result;
    }

    @Override
    public Integer call() {
        LOGGER.info("The configuration folder is here {}", PathConfig.currentPaths.keyConfigDir);
        try {
            assert false;
            LOGGER.info("Assertion evaluation is disabled.");
        } catch (AssertionError e) {
            LOGGER.info("Assertion evaluation is enabled.");
        }

        Debug.ENABLE_DEBUG = debug;

        if (clearPrefs) {
            try {
                Preferences.userNodeForPackage(MainWindowF.class).clear();
                Preferences.userNodeForPackage(ThemeManager.class).clear();
            } catch (Exception e) {
                LOGGER.warn("Could not clear preferences", e);
            }
        }
        if (tacletDir != null) {
            System.setProperty(RuleSourceFactory.STD_TACLET_DIR_PROP_KEY,
                tacletDir.toAbsolutePath().toString());
        }
        GeneralSettings.noPruningClosed = noPruningClosed;
        GeneralSettings.keepFileRepos = keepFileRepos;
        GeneralSettings.disableSpecs = noJmlSpecs;

        if (proverThreads >= 1) {
            int workers = Math.min(proverThreads, Runtime.getRuntime().availableProcessors());
            System.setProperty(ParallelProver.PARALLEL_PROPERTY, "true");
            System.setProperty(ParallelProver.THREADS_PROPERTY, Integer.toString(workers));
        }

        if (Boolean.getBoolean("key.verbose-ui")) {
            verbosity = 4;
        }
        configureLogging(verbosity);

        if (experimental) {
            LOGGER.info("Running in experimental mode ...");
        }
        ProofIndependentSettings.DEFAULT_INSTANCE.getFeatureSettings()
                .setActivateAll(experimental);

        if (showProperties) {
            Properties props = System.getProperties();
            for (var e : props.entrySet()) {
                LOGGER.info("Property: {} = {}", e.getKey(), e.getValue());
            }
            return 0;
        }

        boolean autoMode = auto || autoLoadOnly;
        if (autoSaveSteps != 0) {
            if (autoSaveSteps < 0) {
                LOGGER.error("Illegal autosave period (--auto-save). Value must be a number >= 0");
                return -1;
            }
            AutoSaver.setDefaultValues(autoSaveSteps, !autoMode);
        }
        if (timeout > 0) {
            LOGGER.info("Timeout is set to {}", timeout);
            ProofSettings.DEFAULT_SETTINGS.getStrategySettings().setTimeout(timeout);
        }

        ProofMacro autoMacro = new SkipMacro();
        if (macro != null) {
            for (ProofMacro m : ClassLoaderUtil.loadServices(ProofMacro.class)) {
                if (macro.equals(m.getClass().getSimpleName())) {
                    try {
                        autoMacro = m.getClass().getDeclaredConstructor().newInstance();
                    } catch (ReflectiveOperationException e) {
                        LOGGER.warn("Automatic proof macro can not be instantiated!", e);
                    }
                    break;
                }
            }
            if (macro.isEmpty() || autoMacro instanceof SkipMacro) {
                LOGGER.warn("No automatic proof macro specified.");
            }
        }

        if (autoMode) {
            return runHeadless(autoLoadOnly, autoMacro);
        }

        if (examplesFolder != null) {
            System.setProperty(ExampleChooserF.KEY_EXAMPLE_DIR, examplesFolder);
        }
        startupFiles = List.copyOf(inputFiles);
        startupLoadRecent = loadRecentFile;
        startupShowExamples = inputFiles.isEmpty() && examplesFolder != null
                && ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                        .getShowLoadExamplesDialog();
        startupAutoSaveSteps = autoSaveSteps;
        if (saveAllContracts) {
            LOGGER.warn("--save-all is not supported by the JavaFX UI; ignoring the flag");
        }
        MainApplication.launch(MainApplication.class, new String[0]);
        return 0;
    }

    private int runHeadless(boolean loadOnly, ProofMacro autoMacro) {
        if (inputFiles.isEmpty()) {
            LOGGER.error("No file to load from.");
            return -4;
        }
        boolean allSuccessful = true;
        for (Path file : inputFiles) {
            try (KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(file)) {
                Proof proof = env.getLoadedProof();
                if (proof == null) {
                    LOGGER.info("No proof contained in {}", file);
                    allSuccessful = false;
                    continue;
                }
                int openGoals = proof.openGoals().size();
                boolean alreadyClosed = openGoals == 0;
                if (!loadOnly && !alreadyClosed) {
                    KeyAst.ProofScript script = env.getProofScript();
                    if (script != null) {
                        ProofScriptEngine engine = new ProofScriptEngine(proof);
                        engine.execute(env.getUi(), script);
                    } else if (!(autoMacro instanceof SkipMacro)) {
                        env.getProofControl().runMacro(proof.root(), autoMacro, null);
                    } else {
                        env.getProofControl().startAndWaitForAutoMode(proof);
                    }
                }
                openGoals = proof.openGoals().size();
                LOGGER.info("Number of goals remaining open: {}", openGoals);
                LOGGER.info(openGoals == 0 ? "Proved" : "Not proved");
                if (loadOnly) {
                    // Swing ConsoleUserInterfaceControl exits 0 after loading, regardless of
                    // open goals (used for reload/testing)
                    allSuccessful &= true;
                } else if (alreadyClosed) {
                    // ConsoleUserInterfaceControl exits on an already closed loaded proof
                    allSuccessful &= true;
                } else {
                    allSuccessful &= saveProof(proof, file);
                }
            } catch (Exception e) {
                LOGGER.error("Loading {} failed: {}", file, e.getMessage(), e);
                allSuccessful = false;
            }
        }
        return allSuccessful ? 0 : 1;
    }

    private static boolean saveProof(Proof proof, Path keyProblemFile) {
        String baseName = keyProblemFile.toAbsolutePath().toString();
        int idx = baseName.indexOf(".key");
        if (idx == -1) {
            idx = baseName.indexOf(".proof");
        }
        baseName = baseName.substring(0, idx == -1 ? baseName.length() : idx);
        File f;
        int counter = 0;
        do {
            f = new File(baseName + ".auto." + counter + ".proof");
            counter++;
        } while (f.exists());
        try {
            ProofSaver.saveToFile(f, proof);
            ProofSaver.saveToFile(new File(baseName + ".auto.proof"), proof);
            File csv = new File(MiscTools.toValidFileName(proof.name().toString()) + ".csv");
            try (BufferedWriter writer = new BufferedWriter(
                new OutputStreamWriter(new java.io.FileOutputStream(csv),
                    StandardCharsets.UTF_8))) {
                writer.write(ProofStatisticsDialogF.getCSVStatisticsMessage(proof));
            }
        } catch (IOException e) {
            LOGGER.error("Failed to write proof stats", e);
        }
        return proof.openGoals().isEmpty();
    }

    private static void configureLogging(int verbosity) {
        ch.qos.logback.classic.Logger root =
            (ch.qos.logback.classic.Logger) LoggerFactory
                    .getLogger(org.slf4j.Logger.ROOT_LOGGER_NAME);
        Appender<ILoggingEvent> consoleAppender = root.getAppender("STDOUT");
        if (consoleAppender == null) {
            return;
        }
        consoleAppender.clearAllFilters();
        ThresholdFilter filter = new ThresholdFilter();
        consoleAppender.addFilter(filter);
        filter.setLevel(switch (verbosity) {
            case 0 -> "OFF";
            case 1 -> "ERROR";
            case 2 -> "INFO";
            case 3 -> "DEBUG";
            default -> "TRACE";
        });
        filter.start();
    }
}
