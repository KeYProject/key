/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs;

import java.io.File;
import java.io.IOException;
import java.io.PrintWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.nparser.KeyAst.ProofScript;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.AbstractProblemLoader;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.StatisticsFile;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.TestProperty;
import de.uka.ilkd.key.scripts.ProofScriptEngine;
import de.uka.ilkd.key.settings.ProofSettings;

import org.key_project.logic.Name;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Assertions;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 * This class provides an API for running proves in JUnit test cases.
 * <p>
 * It is not intended to use this class outside of JUnit tests. The API mimics the same behavior as
 * run-all-proves. So {@link #assertLoadability(String)}, {@link #assertLoadability(String)}, and
 * {@link #assertUnProvability(String)} correspond to the commands in the proof collection file.
 * <p>
 * Use the the member variables to configure the execution. Their meaning is identical to the
 * variable in {@link de.uka.ilkd.key.proof.runallproofs.proofcollection.ProofCollection}.
 * <p>
 * This class is used by generated unit tests from the proof collections.
 *
 * @author Alexander Weigl
 * @version 1 (12.07.19)
 * @see GenerateUnitTestsUtil
 */
public class ProveTest {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProveTest.class);

    protected final boolean verbose = Boolean.getBoolean("prooftests.verbose");
    protected String baseDirectory = "";
    protected String statisticsFile = "tmp.csv";
    protected String name = "unnamed_tests";
    protected boolean reloadEnabled = false;
    protected String tempDir = "/tmp";
    protected String globalSettings = "";
    protected String localSettings = "";
    private @Nullable StatisticsFile statistics;

    protected void assertProvability(String file) throws Exception {
        runKey(file, TestProperty.PROVABLE);
    }

    protected void assertUnProvability(String file) throws Exception {
        runKey(file, TestProperty.NOTPROVABLE);
    }

    protected void assertLoadability(String file) throws Exception {
        runKey(file, TestProperty.LOADABLE);
    }

    protected void assertUnLoadability(String file) throws Exception {
        runKey(file, TestProperty.NOTLOADABLE);
    }

    private void runKey(String file, TestProperty testProperty) throws Exception {
        var keyFile = new File(file).toPath();

        // a name for this run. helps to find it in the mass of logger
        final var caseId = "%s|%d".formatted(keyFile.getFileName(), keyFile.hashCode());

        LOGGER.info("{}: Run Test: {} with {}", caseId, file, testProperty);

        // Initialize KeY settings.
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(globalSettings);
        if (localSettings != null && !localSettings.isEmpty()) {
            // local settings must be complete to have desired effect
            ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(localSettings);
        }

        LOGGER.info("({}) Active Settings: {}", caseId,
            ProofSettings.DEFAULT_SETTINGS.settingsToString());

        Assertions.assertTrue(Files.exists(keyFile), "File " + keyFile + " does not exists");

        // File that the created proof will be saved to.
        var proofFile = Paths.get(keyFile.toAbsolutePath() + ".proof");

        LOGGER.info("({}) Proof will be saved to: {}", caseId, proofFile);

        KeYEnvironment<DefaultUserInterfaceControl> env = null;
        Proof loadedProof = null;
        boolean success;
        try {
            LOGGER.info("({}) Start proving", caseId);
            // Initialize KeY environment and load proof.
            var pair = load(keyFile);
            LOGGER.info("({}) Proving done", caseId);
            env = pair.first;
            var script = pair.second;
            loadedProof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");

            AbstractProblemLoader.ReplayResult replayResult = Objects.requireNonNull(
                env.getReplayResult(), "replay result of the loaded proof");
            if (replayResult.hasErrors() && verbose) {
                LOGGER.info("({}) {} Error(s) while loading", caseId, replayResult.getErrorList());
                for (Throwable error : replayResult.getErrorList()) {
                    LOGGER.info("({}) Error", caseId, error);
                }
            }

            if (testProperty == TestProperty.NOTLOADABLE) {
                Assertions.assertTrue(replayResult.hasErrors(),
                    "Loading problem file succeeded but it shouldn't");
                success = true;
            } else {
                Assertions.assertFalse(replayResult.hasErrors(), "Loading problem file failed");

                // For a reload test we are done at this point. Loading was successful.
                if (testProperty == TestProperty.LOADABLE) {
                    success = true;
                    LOGGER.info("({}) Success: loaded", caseId);
                } else {
                    autoMode(env, loadedProof, script);
                    boolean closed = loadedProof.closed();
                    success = (testProperty == TestProperty.PROVABLE) == closed;
                    LOGGER.info("({}) Finished proof: {}", caseId,
                        (closed ? "closed." : "open goal(s)"));
                    appendStatistics(loadedProof, keyFile.toFile());

                    var loadedProofFile = Objects.requireNonNull(
                        loadedProof.getProofFile(), "proof file of the loaded proof");
                    var path = Paths.get("proofs", loadedProofFile.getFileName() + ".proof.xml");
                    saveProofXml(loadedProof, path);

                    if (success) {
                        reload(proofFile, loadedProof);
                    }
                }
            }
        } finally {
            if (loadedProof != null) {
                loadedProof.dispose();
            }
            if (env != null) {
                env.dispose();
            }
        }

        String message = String.format("(%s) %sVerifying property \"%s\"%sfor file: %s",
            caseId,
            success ? "pass: " : "FAIL: ", testProperty.toString().toLowerCase(),
            success ? " was successful " : " failed ", keyFile);

        if (!success) {
            Assertions.fail(message);
        }
    }

    public static void saveProofXml(Proof loadedProof, Path path) throws IOException {
        // Files.createDirectories(path.getParent());
        // try (var out = new PrintWriter(new GZIPOutputStream(Files.newOutputStream(path)))) {
        // toXml(out, loadedProof.root());
        // }
    }

    private static void toXml(PrintWriter out, Node node) {
        Name name1;
        try {
            name1 = Objects.requireNonNull(node.getAppliedRuleApp(), "applied rule app").rule()
                    .name();
        } catch (NullPointerException e) {
            name1 = new Name("<null>");
        }
        out.format("\n<node label=\"%s\" taclet=\"%s\">", node.getNodeInfo().getBranchLabel(),
            name1);
        out.format("\n<raw><![CDATA[%s]]>\n</raw>", node.sequent());
        out.format("\n<lpr><![CDATA[%s]]>\n</lpr>",
            LogicPrinter.quickPrintSequent(node.sequent(), node.proof().getServices()));
        out.format("\n<children>\n");
        for (Node child : node.children()) {
            toXml(out, child);
        }
        out.format("</children>\n");
        out.format("</node>\n");
    }

    /**
     * Skips the save-and-reload step of provable cases when set to {@code false}
     * ({@code -Dkey.rap.reload=false}, forwarded by the gradle tasks via
     * {@code -PrapReload=false}). Reloading roughly doubles the wall time of a full run and
     * also writes the reproduced proofs over the {@code .proof} files in the examples tree,
     * which is unwanted noise when the run only gates prover behavior or timing.
     */
    private static final boolean RELOAD_ALLOWED =
        Boolean.parseBoolean(System.getProperty("key.rap.reload", "true"));

    /**
     * Override this method in order to change reload behaviour.
     */
    private void reload(Path proofFile, Proof loadedProof) throws Exception {
        if (reloadEnabled && RELOAD_ALLOWED) {
            System.err.println("Test reloadability.");
            // Save the available proof to a temporary file.
            ProofSaver.saveToFile(proofFile, loadedProof);
            boolean reloadedClosed = reloadProof(proofFile);

            Assertions.assertEquals(loadedProof.closed(), reloadedClosed,
                "Reloaded proof did not close: " + proofFile);
            debugOut("... success: reloaded.");
        }
    }

    /**
     * By overriding this method we can change the way how we invoke automode, for instance if we
     * want to use a different strategy.
     */
    private void autoMode(KeYEnvironment<DefaultUserInterfaceControl> env, Proof loadedProof,
            @Nullable ProofScript script) throws Exception {
        // Run KeY prover.
        if (script == null) {
            // auto mode
            Objects.requireNonNull(env.getProofControl(), "proof control of the KeY environment")
                    .startAndWaitForAutoMode(loadedProof);
        } else {
            // ... script
            ProofScriptEngine pse = new ProofScriptEngine(
                Objects.requireNonNull(env.getLoadedProof(), "loaded proof"));
            pse.execute(env.getUi(), script);
        }
    }

    /*
     * has resemblances with KeYEnvironment.load ...
     */
    // Pair's type parameters cannot be @Nullable, but getProofScript() is @Nullable (auto-mode
    // runs have no proof script); callers null-check the second component.
    @SuppressWarnings("NullAway")
    private Pair<KeYEnvironment<DefaultUserInterfaceControl>, @Nullable ProofScript> load(
            Path keyFile)
            throws ProblemLoaderException {
        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(keyFile);
        return new Pair<>(env, env.getProofScript());
    }

    /**
     * Reload proof that was previously saved at the location corresponding to the given
     * {@link File} object.
     *
     * @param proofFile File that contains the proof that will be (re-)loaded.
     */
    private boolean reloadProof(Path proofFile) throws Exception {
        /*
         * Reload proof and dispose corresponding KeY environment immediately afterwards. If no
         * exception is thrown it is assumed that loading works properly.
         */
        KeYEnvironment<DefaultUserInterfaceControl> proofLoadEnvironment = null;
        Proof reloadedProof = null;
        try {
            proofLoadEnvironment = KeYEnvironment.load(proofFile);

            AbstractProblemLoader.ReplayResult result = Objects.requireNonNull(
                proofLoadEnvironment.getReplayResult(), "replay result");
            if (result.hasErrors()) {
                List<Throwable> errorList = result.getErrorList();
                for (Throwable ex : errorList) {
                    LOGGER.error("Error", ex);
                }
                throw errorList.getFirst();
            }

            reloadedProof =
                Objects.requireNonNull(proofLoadEnvironment.getLoadedProof(), "loaded proof");
            return reloadedProof.closed();
        } catch (Throwable t) {
            throw new Exception(
                "Exception while loading proof (see cause for details): " + proofFile, t);
        } finally {
            if (reloadedProof != null) {
                reloadedProof.dispose();
            }
            if (proofLoadEnvironment != null) {
                proofLoadEnvironment.dispose();
            }
        }
    }

    protected @Nullable StatisticsFile getStatisticsFile() throws IOException {
        if (!statisticsFile.isEmpty()) {
            if (statistics == null) {
                // Always give each JVM its own statistics file
                // (<statisticsFile-base>.<pid>.csv): under parallel test forks (testRAP)
                // concurrent appends from separate processes to one shared path interleave
                // mid-line. Combine and sort the per-process files after the run when a single
                // listing is wanted. Insert the pid before the .csv extension so the per-fork
                // file keeps a single .csv suffix (statisticsFile already ends in .csv).
                long pid = ProcessHandle.current().pid();
                String path = statisticsFile.endsWith(".csv")
                        ? statisticsFile.substring(0, statisticsFile.length() - ".csv".length())
                            + "." + pid + ".csv"
                        : statisticsFile + "." + pid + ".csv";
                statistics = new StatisticsFile(new File(path));
                statistics.setUp(false);
            }
            return statistics;
        }
        return null;
    }

    private void appendStatistics(Proof loadedProof, File keyFile) {
        // Write statistics.
        try {
            StatisticsFile statisticsFile = getStatisticsFile();
            if (statisticsFile != null) {
                statisticsFile.appendStatistics(loadedProof, keyFile.toPath());
            }
        } catch (IOException e) {
            LOGGER.warn("Failed to append stats", e);
        }
    }

    private void debugOut(String format, Object... args) {
        if (verbose) {
            System.err.format(format, args);
        }
    }
}
