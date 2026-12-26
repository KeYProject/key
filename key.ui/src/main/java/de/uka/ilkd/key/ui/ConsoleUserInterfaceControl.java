/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.ui;

import java.io.*;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.AbstractProofControl;
import de.uka.ilkd.key.control.TermLabelVisibilityManager;
import de.uka.ilkd.key.control.UserInterfaceControl;
import de.uka.ilkd.key.control.instantiation_model.TacletInstantiationModel;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.core.Main;
import de.uka.ilkd.key.gui.actions.ShowProofStatistics;
import de.uka.ilkd.key.gui.notification.events.NotificationEvent;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.Statistics;
import de.uka.ilkd.key.proof.event.ProofDisposedEvent;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.ProblemInitializer;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.init.ProofOblInput;
import de.uka.ilkd.key.proof.io.ProblemLoader;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.rule.IBuiltInRuleApp;
import de.uka.ilkd.key.scripts.ProofScriptEngine;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.util.ExceptionTools;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.prover.engine.ProverCore;
import org.key_project.prover.engine.TaskFinishedInfo;
import org.key_project.prover.engine.TaskStartedInfo;
import org.key_project.prover.engine.TaskStartedInfo.TaskKind;
import org.key_project.prover.engine.impl.DefaultTaskFinishedInfo;
import org.key_project.prover.engine.impl.DefaultTaskStartedInfo;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.parsing.Location;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Implementation of {@link UserInterfaceControl} used by command line interface of KeY.
 */
@NullMarked
public class ConsoleUserInterfaceControl extends AbstractMediatorUserInterfaceControl {
    private static final Logger LOGGER = LoggerFactory.getLogger(ConsoleUserInterfaceControl.class);

    private static final int PROGRESS_BAR_STEPS = 50;
    private static final String PROGRESS_MARK = ">";

    // Substitute for TaskTree (GUI) to facilitate side proofs in console mode
    ImmutableList<Proof> proofStack = ImmutableList.nil();

    final KeYMediator mediator;

    // for a progress bar
    int progressMax = 0;

    // flag to indicate that a file should merely be loaded not proved. (for
    // "reload" testing)
    private final boolean loadOnly;

    /**
     * Current key problem file that is attempted to be proven.
     */
    private @Nullable Path keyProblemFile = null;

    /**
     * We want to record whether there was a proof that could not be proven. {@link Main} calls
     * System.exit() after all files have been loaded with
     * {@link AbstractMediatorUserInterfaceControl#loadProblem(Path)}.
     * Program return value depends on whether there has been a proof attempt that was not
     * successful.
     */
    public boolean allProofsSuccessful = true;

    /**
     * The console UI creates its mediator while the receiver is still under initialization
     * (EISOP initialization check) and passes itself to the {@link KeYMediator} constructor;
     * the mediator only observes the UI after construction completes, suppressed with scoped
     * keys.
     */
    @SuppressWarnings({ "nullness:assignment.type.incompatible",
        "nullness:argument.type.incompatible" })
    public ConsoleUserInterfaceControl(boolean loadOnly) {
        this.mediator = new KeYMediator(this);
        this.loadOnly = loadOnly;
    }

    private void printResults(final int openGoals, TaskFinishedInfo info,
            @Nullable Object result2) {
        LOGGER.info("]"); // end progress bar
        LOGGER.info("[ DONE  ... rule application ]");
        if (LOGGER.isDebugEnabled()) {
            LOGGER.debug("\n== Proof {} ==", (openGoals > 0 ? "open" : "closed"));
            Proof proof = (Proof) info.getProof();
            if (proof == null) {
                // the statistics are only printed for a loaded proof
                throw new NullPointerException("No proof for statistics.");
            }
            final Statistics stat = proof.getStatistics();
            LOGGER.debug("Proof steps: {}", stat.nodes);
            LOGGER.debug("Branches: {}", stat.branches);
            LOGGER.debug("Automode Time: {} ms", stat.autoModeTimeInMillis);
            LOGGER.debug("Time per step: {} ms", stat.timePerStepInMillis);
        }
        LOGGER.info("Number of goals remaining open: {}", openGoals);
        if (openGoals == 0) {
            LOGGER.info("Proved");
        } else {
            LOGGER.info("Not proved");
        }
        // this seems to be a good place to free some memory
        Runtime.getRuntime().gc();

        /*
         * It is assumed that this part of the code is never reached, unless a value has been
         * assigned to keyProblemFile in method loadProblem(File).
         */
        assert keyProblemFile != null : "Unexcpected null pointer. Trying to"
            + " save a proof but no corresponding key problem file is " + "available.";
        Proof proof = (Proof) info.getProof();
        if (proof == null) {
            // a proof is always saved once its task has finished
            throw new NullPointerException("No proof to save.");
        }
        Path currentKeyFile = keyProblemFile;
        if (currentKeyFile == null) {
            // a proof is only saved when a key problem file was loaded
            throw new NullPointerException("No key problem file for saving the proof.");
        }
        allProofsSuccessful &= saveProof(result2, proof, currentKeyFile);
        /*
         * We "delete" the value of keyProblemFile at this point by assigning null to it. That way
         * we prevent KeY from saving another proof (that belongs to another key problem file) for a
         * key problem file whose execution cycle has already been finished (and whose proof has
         * already been saved). It is assumed that a new value has been assigned beforehand in
         * method loadProblem(File), if this part of the code is reached again.
         */
        keyProblemFile = null;
    }

    @Override
    public void taskFinished(TaskFinishedInfo info) {
        super.taskFinished(info);
        progressMax = 0; // reset progress bar marker
        final Proof proof = (Proof) info.getProof();
        final Object result = info.getResult();
        if (proof == null) {
            LOGGER.info("Proof loading failed");
            if (result instanceof Throwable thrown) {
                LOGGER.info("Proof loading failed", thrown);
            } else {
                LOGGER.info("Proof loading failed");
            }
            System.exit(1);
        }
        // proof is non-null here: the null branch above terminates the program with
        // System.exit(1), which NullAway does not model as terminating.
        final Proof loadedProof =
            Objects.requireNonNull(proof, "no proof when the task finished");
        final int openGoals = loadedProof.openGoals().size();
        if (info.getSource() instanceof ProverCore
                || info.getSource() instanceof KeyAst.ProofScript) {
            printResults(openGoals, info, result);
        } else if (info.getSource() instanceof ProblemLoader) {
            if (result != null) {
                String keyProblemFileText =
                    keyProblemFile == null ? "null" : keyProblemFile.toString();
                if (result instanceof Throwable thrown) {
                    LOGGER.error("Loading {} failed:\n{}", keyProblemFileText,
                        formatLoadError(thrown));
                    LOGGER.debug("Exception: ", thrown);
                } else {
                    LOGGER.error("Loading {} failed: {}", keyProblemFileText, result);
                }
                System.exit(-1);
            }
            if (loadOnly || openGoals == 0) {
                LOGGER.info("Number of open goals after loading: {}", openGoals);
                System.exit(0);
            }
            ProblemLoader problemLoader = (ProblemLoader) info.getSource();
            if (problemLoader.hasProofScript()) {
                try {
                    var script = problemLoader.getProofScript();
                    if (script != null) {
                        ProofScriptEngine pse =
                            new ProofScriptEngine(loadedProof);
                        this.taskStarted(
                            new DefaultTaskStartedInfo(TaskKind.Macro, "Script started", 0));
                        pse.execute(this, script);
                        // The start and end messages are fake to persuade the system ...
                        // All this here should refactored anyway ...
                        this.taskFinished(
                            new DefaultTaskFinishedInfo(script, null, loadedProof, 0, 0, 0));
                    }
                } catch (Exception e) {
                    LOGGER.debug("", e);
                    System.exit(-1);
                }
            } else if (macroChosen()) {
                applyMacro();
            } else {
                finish(loadedProof);
            }
        }
    }

    @Override
    public void taskStarted(TaskStartedInfo info) {
        super.taskStarted(info);
        progressMax = info.size();
        if (TaskKind.Strategy.equals(info.kind())) {
            System.out.println(info.message() + " ["); // start progress bar
        } else {
            System.out.println(info.message());
        }
    }

    @Override
    public void loadProblem(Path file) {
        /*
         * Current file is stored in a private field. It will be used in method printResults() to
         * determine file names, in which proofs will be written.
         */
        keyProblemFile = file;
        getProblemLoader(file, null, null, null, mediator).runSynchronously();
    }

    /**
     * loads the problem or proof from the given file
     *
     * @param file the File with the problem description or the proof
     * @param classPath the class path entries to use.
     * @param bootClassPath the boot class path to use.
     * @param includes the included files to use
     */
    public void loadProblem(Path file, List<Path> classPath, Path bootClassPath,
            List<Path> includes) {
        ProblemLoader problemLoader =
            getProblemLoader(file, classPath, bootClassPath, includes, getMediator());
        problemLoader.runAsynchronously();
    }

    @Override
    public void loadProofFromBundle(Path proofBundle, Path proofFilename) {
        ProblemLoader problemLoader =
            getProblemLoader(proofBundle, null, null, null, getMediator());
        problemLoader.setProofPath(proofFilename);
        problemLoader.runAsynchronously();
    }

    @Override
    public void registerProofAggregate(ProofAggregate pa) {
        super.registerProofAggregate(pa);
        Proof firstProof = pa.getFirstProof();
        if (firstProof == null) {
            // a registered proof aggregate always contains at least one proof
            throw new NullPointerException("No first proof in the aggregate.");
        }
        mediator.getSelectionModel().setSelectedProof(firstProof);
        proofStack = proofStack.prepend(firstProof);
    }

    void finish(Proof proof) {
        getProofControl().startAndWaitForAutoMode(proof);
        LOGGER.debug("{}", proof.getStatistics());
    }

    @Override
    public final void progressStarted(Object sender) {
        LOGGER.debug("ConsoleUserInterfaceControl.progressStarted({})", sender);
    }

    @Override
    public final void progressStopped(Object sender) {
        LOGGER.debug("ConsoleUserInterfaceControl.progressStopped({})", sender);
    }

    @Override
    public final void reportException(Object sender, ProofOblInput input, Exception e) {
        LOGGER.error("Error while processing {}:\n{}", input, formatLoadError(e));
        LOGGER.debug("ConsoleUserInterfaceControl.reportException({},{})", sender, input, e);
    }

    /**
     * Renders a load/parse error in a human-readable, multi-line form for the command line: every
     * contained problem with its message, its source location and - when the source is available -
     * the offending line with a caret pointing at the column.
     * <p>
     * This reuses {@link ExceptionTools#getMessages(Throwable)} (the same extraction the GUI relies
     * on) so the console reports the same concrete messages and positions as the dialog, without
     * any dependency on the GUI.
     *
     * @param error the throwable describing the failure
     * @return a formatted, possibly multi-line description
     */
    public static String formatLoadError(Throwable error) {
        StringBuilder sb = new StringBuilder();
        List<PositionedString> messages = ExceptionTools.getMessages(error);
        for (PositionedString ps : messages) {
            if (sb.length() > 0) {
                sb.append(System.lineSeparator());
            }
            Location loc = ps.getLocation();
            sb.append(ps.getText());
            URI fileUri = loc.getFileUri();
            if (fileUri != null && !loc.getPosition().isNegative()) {
                sb.append(System.lineSeparator())
                        .append("  at ").append(fileUri).append(':')
                        .append(loc.getPosition().line()).append(':')
                        .append(loc.getPosition().column());
                appendSourceExcerpt(sb, fileUri, loc.getPosition());
            } else if (fileUri != null) {
                sb.append(System.lineSeparator()).append("  at ").append(fileUri);
            }
        }
        return sb.toString();
    }

    /** Appends the offending source line and a caret under the error column, if readable. */
    private static void appendSourceExcerpt(StringBuilder sb, URI fileUri,
            org.key_project.util.parsing.Position pos) {
        try {
            List<String> lines = Files.readAllLines(Path.of(fileUri));
            int lineNo = pos.line();
            if (lineNo >= 1 && lineNo <= lines.size()) {
                String line = lines.get(lineNo - 1);
                sb.append(System.lineSeparator()).append("    ").append(line);
                sb.append(System.lineSeparator()).append("    ")
                        .append(" ".repeat(Math.max(0, pos.column() - 1))).append('^');
            }
        } catch (Exception ignore) {
            // best effort: no excerpt if the source cannot be read
        }
    }

    @Override
    public final void reportStatus(Object sender, String status, int progress) {
        LOGGER.debug("ConsoleUserInterfaceControl.reportStatus({},{},{})", sender, status,
            progress);
    }

    @Override
    public final void reportStatus(Object sender, String status) {
        LOGGER.debug("ConsoleUserInterfaceControl.reportStatus({},{})", sender, status);
    }

    @Override
    public final void resetStatus(Object sender) {
        LOGGER.debug("ConsoleUserInterfaceControl.resetStatus({})", sender);
    }

    @Override
    public final void taskProgress(int position) {
        super.taskProgress(position);
        if (progressMax > 0) {
            if ((position * PROGRESS_BAR_STEPS) % progressMax == 0) {
                System.out.print(PROGRESS_MARK);
            }
        }
    }

    @Override
    public final void setMaximum(int maximum) {
        LOGGER.debug("ConsoleUserInterfaceControl.setMaximum({})", maximum);
    }

    @Override
    public final void setProgress(int progress) {
        LOGGER.debug("ConsoleUserInterfaceControl.setProgress({})", progress);
    }

    @Override
    public void completeAndApplyTacletMatch(TacletInstantiationModel[] models, Goal goal) {
        LOGGER.debug("Taclet match completion not supported by console.");
    }

    @Override
    public final void openExamples() {
        LOGGER.info("Open Examples not suported by console UI.");
    }

    @Override
    public final ProblemInitializer createProblemInitializer(Profile profile) {
        return new ProblemInitializer(this, new Services(profile), this);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void proofDisposing(ProofDisposedEvent e) {
        super.proofDisposing(e);
        if (!proofStack.isEmpty()) {
            Proof p = proofStack.head();
            proofStack = proofStack.removeAll(p);
            assert p.name().equals(e.getSource().name());
            mediator.getSelectionModel().setSelectedProof(proofStack.head());
        } else {
            // proofStack might be empty, though proof != null. This can
            // happen for symbolic execution tests, if proofCreated was not
            // called by the test setup.
        }
    }

    @Override
    public final boolean selectProofObligation(InitConfig initConfig) {
        ProofObligationSelector sel = new ConsoleProofObligationSelector(this, initConfig);
        return sel.selectProofObligation();
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public KeYMediator getMediator() {
        return mediator;
    }

    @Override
    public void notify(NotificationEvent event) {
        LOGGER.trace("{}", event);
    }

    @Override
    public @Nullable IBuiltInRuleApp completeBuiltInRuleApp(IBuiltInRuleApp app, Goal goal,
            boolean forced) {
        return AbstractProofControl.completeBuiltInRuleAppByDefault(app, goal, forced);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void reportWarnings(ImmutableSet<PositionedString> warnings) {
        warnings.forEach(it -> LOGGER.info("{}", it));
    }

    /**
     * Save proof.
     *
     * @param result the result
     * @param proof the proof
     * @param keyProblemFile the key problem file
     * @return true, if successful
     */
    public static boolean saveProof(@Nullable Object result, Proof proof, Path keyProblemFile) {
        if (result instanceof Throwable) {
            throw new RuntimeException("Error in batchmode.", (Throwable) result);
        }

        // Save the proof before exit.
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
            // a copy with running number to compare different runs
            ProofSaver.saveToFile(new File(f.getAbsolutePath()), proof);
            // save current proof under common name as well
            ProofSaver.saveToFile(new File(baseName + ".auto.proof"), proof);

            // save proof statistics
            ShowProofStatistics.getCSVStatisticsMessage(proof);
            File file = new File(MiscTools.toValidFileName(proof.name().toString()) + ".csv");
            try (BufferedWriter writer =
                new BufferedWriter(
                    new OutputStreamWriter(new FileOutputStream(file), StandardCharsets.UTF_8))) {
                writer.write(ShowProofStatistics.getCSVStatisticsMessage(proof));
            }
        } catch (IOException e) {
            LOGGER.error("Failed to write proof stats", e);
        }
        // Says true if all Proofs have succeeded,
        // or false if there is at least one open Proof
        return proof.openGoals().isEmpty();
    }

    @Override
    public TermLabelVisibilityManager getTermLabelVisibilityManager() {
        // the console UI does not maintain visible term labels; an empty manager is returned
        return new TermLabelVisibilityManager();
    }
}
