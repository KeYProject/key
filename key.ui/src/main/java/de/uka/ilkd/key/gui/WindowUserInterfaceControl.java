/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.io.File;
import java.nio.file.Path;
import java.util.*;
import java.util.function.Consumer;
import java.util.stream.Collectors;
import javax.swing.*;

import de.uka.ilkd.key.control.AbstractProofControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.control.TermLabelVisibilityManager;
import de.uka.ilkd.key.control.UserInterfaceControl;
import de.uka.ilkd.key.control.instantiation_model.TacletInstantiationModel;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.gui.mergerule.MergeRuleCompletion;
import de.uka.ilkd.key.gui.notification.events.GeneralFailureEvent;
import de.uka.ilkd.key.gui.notification.events.NotificationEvent;
import de.uka.ilkd.key.gui.tacletmatch.TacletMatchDialog;
import de.uka.ilkd.key.gui.tacletmatch.classic.TacletMatchCompletionDialog;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.macros.ProofMacro;
import de.uka.ilkd.key.macros.ProofMacroFinishedInfo;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.event.ProofDisposedEvent;
import de.uka.ilkd.key.proof.init.*;
import de.uka.ilkd.key.proof.init.IPersistablePO.LoadedPOContainer;
import de.uka.ilkd.key.proof.io.*;
import de.uka.ilkd.key.proof.io.AbstractProblemLoader.ReplayResult;
import de.uka.ilkd.key.rule.IBuiltInRuleApp;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ViewSettings;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.ui.AbstractMediatorUserInterfaceControl;
import de.uka.ilkd.key.ui.MediatorProofControl;
import de.uka.ilkd.key.util.KeYConstants;
import de.uka.ilkd.key.util.MiscTools;
import de.uka.ilkd.key.util.ThreadUtilities;

import org.key_project.prover.engine.ProverCore;
import org.key_project.prover.engine.TaskFinishedInfo;
import org.key_project.prover.engine.TaskStartedInfo;
import org.key_project.prover.engine.impl.ApplyStrategyInfo;
import org.key_project.ui.util.SwingUtil;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

import org.antlr.v4.runtime.misc.ParseCancellationException;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Implementation of {@link UserInterfaceControl} which controls the {@link MainWindow} with the
 * typical user interface of KeY.
 *
 * @author Mattias Ulbrich
 */
@NullMarked
public class WindowUserInterfaceControl extends AbstractMediatorUserInterfaceControl {
    private static final Logger LOGGER = LoggerFactory.getLogger(WindowUserInterfaceControl.class);

    private final MainWindow mainWindow;

    private final LinkedList<InteractiveRuleApplicationCompletion> completions =
        new LinkedList<>();

    public WindowUserInterfaceControl(MainWindow mainWindow) {
        this.mainWindow = mainWindow;
        completions.add(new FunctionalOperationContractCompletion());
        completions.add(new DependencyContractCompletion());
        completions.add(new LoopInvariantRuleCompletion());
        completions.add(new BlockContractInternalCompletion(mainWindow));
        completions.add(new BlockContractExternalCompletion(mainWindow));
        completions.add(MergeRuleCompletion.INSTANCE);
    }

    @Override
    protected MediatorProofControl createProofControl() {
        return new MediatorProofControl(this) {
            /**
             * {@inheritDoc}
             */
            @Override
            public boolean isAutoModeSupported(Proof proof) {
                return super.isAutoModeSupported(proof)
                        && mainWindow.getProofList().containsProof(proof);
            }
        };
    }

    public void loadProblem(Path file, Consumer<ProblemLoader> configure) {
        ProblemLoader problemLoader = getProblemLoader(file, null, null, null, getMediator());
        configure.accept(problemLoader);
        mainWindow.addRecentFile(file.toAbsolutePath().toString(),
            problemLoader.getProfileOfNewProofs(),
            problemLoader.isLoadSingleJavaFile(),
            problemLoader.getAdditionalProfileOptions());
        problemLoader.runAsynchronously();
    }

    /**
     * loads the problem or proof from the given file
     *
     * @param file the File with the problem description or the proof
     * @param classPath the class path entries to use.
     * @param bootClassPath the boot class path to use.
     */
    public void loadProblem(Path file, @Nullable List<Path> classPath,
            @Nullable Path bootClassPath, @Nullable List<Path> includes) {
        mainWindow.addRecentFile(file.toAbsolutePath().toString(), null, false, null);
        ProblemLoader problemLoader =
            getProblemLoader(file, classPath, bootClassPath, includes, getMediator());
        problemLoader.runAsynchronously();
    }

    public void loadProblem(Path file, Profile profile) {
        loadProblem(file, (pl) -> pl.setProfileOfNewProofs(profile));
    }

    @Override
    public void loadProblem(Path file) {
        loadProblem(file, null, null, null);
    }

    @Override
    public void loadProofFromBundle(Path proofBundle, Path proofFilename) {
        mainWindow.addRecentFile(proofBundle.toAbsolutePath().toString(), null, false, null);
        ProblemLoader problemLoader =
            getProblemLoader(proofBundle, null, null, null, getMediator());
        problemLoader.setProofPath(proofFilename);
        problemLoader.runAsynchronously();
    }

    @Override
    public void progressStarted(Object sender) {
        mainWindow.getMediator().stopInterface(true);
    }

    @Override
    public void progressStopped(Object sender) {
        // no need to call startInterface(), will be done by ProblemLoader once loading is done
    }

    @Override
    public void reportException(Object sender, ProofOblInput input, Exception e) {
        IssueDialog.showExceptionDialog(mainWindow, e);
    }

    @Override
    public void reportStatus(Object sender, String status, int progress) {
        mainWindow.setStatusLine(status, progress);
    }

    @Override
    public void reportStatus(Object sender, String status) {
        mainWindow.setStatusLine(status);
    }

    @Override
    public void resetStatus(Object sender) {
        mainWindow.setStandardStatusLine();
    }

    @Override
    public void taskFinished(TaskFinishedInfo info) {
        super.taskFinished(info);
        // ensure all UI modifying operations are done on the UI thread
        SwingUtilities.invokeLater(() -> taskFinishedInternal(info));
    }

    // info.getResult() is only an ApplyStrategyInfo for ProverCore sources; cast is safe here.
    @SuppressWarnings("unchecked")
    private void taskFinishedInternal(TaskFinishedInfo info) {
        if (info != null && info.getSource() instanceof ProverCore) {
            if (!isAtLeastOneMacroRunning()) {
                resetStatus(this);
            }
            ApplyStrategyInfo<Goal> result =
                (ApplyStrategyInfo<Goal>) info.getResult();

            final Proof proof = (Proof) info.getProof();
            if (proof != null && !proof.isDisposed() && !proof.closed()
                    && mainWindow.getMediator().getSelectedProof() == proof) {
                Goal g = result == null ? null : result.nonCloseableGoal();
                if (g == null) {
                    try {
                        g = proof.openGoals().head();
                    } catch (NoSuchElementException e) {
                        // all closed
                    }
                }
                if (g != null) {
                    mainWindow.getMediator().goalChosen(g);
                    if (inStopAtFirstUncloseableGoalMode(proof)) {
                        // iff Stop on non-closeable Goal is selected a little
                        // popup is generated and proof is stopped
                        AutoDismissDialog dialog = new AutoDismissDialog(
                            "Couldn't close Goal Nr. " + g.node().serialNr() + " automatically");
                        dialog.show();
                    }
                }
                if (!isAtLeastOneMacroRunning()) {
                    showNotification("Automated proof search", info.toString());
                }
            }
            mainWindow.displayResults(info.toString());
        } else if (info != null && info.getSource() instanceof ProofMacro macro) {
            if (!isAtLeastOneMacroRunning()) {
                mainWindow.hideStatusProgress();
                assert info instanceof ProofMacroFinishedInfo;
                // Show the macro's aggregate result (total rules applied / goals closed). Without
                // this the status line keeps whatever the macro's last internal strategy run left
                // there -- a tiny partial count rather than the whole macro's work.
                mainWindow.displayResults(info.toString());
                final Proof proof = (Proof) info.getProof();
                if (proof != null && !proof.closed()
                        && mainWindow.getMediator().getSelectedProof() == proof) {
                    Goal g = proof.openGoals().head();
                    mainWindow.getMediator().goalChosen(g);
                    if (inStopAtFirstUncloseableGoalMode(proof)) {
                        // iff Stop on non-closeable Goal is selected a little
                        // popup is generated and proof is stopped
                        AutoDismissDialog dialog = new AutoDismissDialog(
                            "Couldn't close Goal Nr. " + g.node().serialNr() + " automatically");
                        dialog.show();
                    }
                    if (!isAtLeastOneMacroRunning()) {
                        showNotification(macro.getName(), info.toString());
                    }
                }
            }
        } else if (info != null && info.getSource() instanceof ProblemLoader problemLoader) {
            resetStatus(this);
            Throwable result = (Throwable) info.getResult();
            if (result != null) {
                LOGGER.error("", result);
                if (result instanceof ParseCancellationException) {
                    Throwable cause = result.getCause();
                    if (cause != null) {
                        result = cause;
                    }
                }
                IssueDialog.showExceptionDialog(mainWindow, result);
            } else if (getMediator().getUI().isSaveOnly()) {
                mainWindow.displayResults("Finished Saving!");
            } else {
                KeYMediator mediator = mainWindow.getMediator();
                Services services = mediator.getServices();
                if (services == null) {
                    // a successfully loaded problem always provides services
                    throw new NullPointerException("No services available after loading.");
                }
                mediator.getNotationInfo().refresh(services);
                if (problemLoader.hasProofScript()) {
                    KeyAst.ProofScript scriptAndLoc = problemLoader.getProofScript();
                    if (scriptAndLoc != null) {
                        ProofScriptWorker psw =
                            new ProofScriptWorker(mainWindow.getMediator(), scriptAndLoc);
                        psw.init();
                        psw.execute();
                    }
                } else if (macroChosen()) {
                    applyMacro();
                }
            }
        } else {
            resetStatus(this);
            if (info != null && !info.toString().isEmpty()) {
                mainWindow.displayResults(info.toString());
            }
        }
    }

    /**
     * Show a notification, if enabled by the settings.
     *
     * @param title header
     * @param text body
     */
    private void showNotification(String title, String text) {
        var mode =
            ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings().notificationAfterMacro();
        if (mode.equals(ViewSettings.NOTIFICATION_ALWAYS)) {
            SwingUtil.showNotification(title, text);
        } else if (mode.equals(ViewSettings.NOTIFICATION_UNFOCUSED)) {
            if (!MainWindow.getInstance().isActive()) {
                SwingUtil.showNotification(title, text);
            }
        }
    }

    // STOPMODE_OPTIONS_KEY is registered in StrategyProperties' DEFAULT_MAP and copied into every
    // instance, so getProperty can never return null here
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    protected boolean inStopAtFirstUncloseableGoalMode(Proof proof) {
        return Objects
                .requireNonNull(
                    proof.getSettings().getStrategySettings().getActiveStrategyProperties()
                            .getProperty(StrategyProperties.STOPMODE_OPTIONS_KEY),
                    StrategyProperties.STOPMODE_OPTIONS_KEY)
                .equals(StrategyProperties.STOPMODE_NONCLOSE);
    }

    @Override
    public void taskProgress(int position) {
        super.taskProgress(position);
        mainWindow.getStatusLine().setProgress(position);

    }

    @Override
    public void taskStarted(TaskStartedInfo info) {
        super.taskStarted(info);
        mainWindow.setStatusLine(info.message(), info.size());
    }

    @Override
    public void setMaximum(int maximum) {
        mainWindow.getStatusLine().setProgressBarMaximum(maximum);
    }

    @Override
    public void setProgress(int progress) {
        mainWindow.getStatusLine().setProgress(progress);
    }

    @Override
    public void notifyAutoModeBeingStarted() {
        mainWindow.setCursor(new java.awt.Cursor(java.awt.Cursor.WAIT_CURSOR));
        super.notifyAutoModeBeingStarted();
    }

    @Override
    public void notifyAutomodeStopped() {
        mainWindow.setCursor(new java.awt.Cursor(java.awt.Cursor.DEFAULT_CURSOR));
        super.notifyAutomodeStopped();
    }

    @Override
    public void completeAndApplyTacletMatch(TacletInstantiationModel[] models, Goal goal) {
        // the redesigned dialog is the default; the classic one is offered as a migration fallback
        if (ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .isUseClassicTacletDialog()) {
            new TacletMatchCompletionDialog(mainWindow, models, goal, mainWindow.getMediator());
        } else {
            new TacletMatchDialog(mainWindow, models, goal, mainWindow.getMediator());
        }
    }

    @Override
    public boolean confirmTaskRemoval(String string) {
        int answer = JOptionPane.showConfirmDialog(MainWindow.getInstance(), string,
            "Abandon Proof", JOptionPane.YES_NO_OPTION);
        return answer == JOptionPane.YES_OPTION;
    }

    @Override
    public void openExamples() {
        mainWindow.openExamples();
    }

    @Override
    public @Nullable IBuiltInRuleApp completeBuiltInRuleApp(IBuiltInRuleApp app, Goal goal,
            boolean forced) {
        if (mainWindow.getMediator().isInAutoMode()) {
            return AbstractProofControl.completeBuiltInRuleAppByDefault(app, goal, forced);
        }
        IBuiltInRuleApp result = app;
        for (InteractiveRuleApplicationCompletion compl : completions) {
            if (compl.canComplete(app)) {
                result = compl.complete(app, goal, forced);
                break;
            }
        }
        return (result != null && result.complete()) ? result : null;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public KeYMediator getMediator() {
        return mainWindow.getMediator();
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public AbstractProblemLoader load(@Nullable Profile profile, Path file,
            @Nullable List<Path> classPath,
            @Nullable Path bootClassPath, @Nullable List<Path> includes,
            @Nullable Properties poPropertiesToForce,
            boolean forceNewProfileOfNewProofs, @Nullable Consumer<Proof> callback)
            throws ProblemLoaderException {
        if (file != null) {
            mainWindow.getRecentFiles().addRecentFile(file.toAbsolutePath().toString(), profile,
                false, null);
        }
        try {
            getMediator().stopInterface(true);
            return super.load(profile, file, classPath, bootClassPath, includes,
                poPropertiesToForce, forceNewProfileOfNewProofs, callback);
        } finally {
            getMediator().startInterface(true);
        }
    }

    /**
     * Save proof in file. If autoSave is on, this will potentially overwrite already existing proof
     * files with the same name. Otherwise, the save dialog pops up. For loaded proofs both are
     * turned off by default, i.e. only manual saving is possible, and the save dialog never pops up
     * automatically (except for hitting the "Save ..." or "Save current proof" button).
     *
     * @param proof the proof to be saved
     * @param fileExtension the respective file extension
     * @return the saved proof as a file
     */
    // GeneralFailureEvent is deprecated; the successor IssueDialog would bypass the configurable
    // notification pipeline (NotificationManager/tasks), so keep the notification event here.
    @SuppressWarnings("deprecation")
    public @Nullable Path saveProof(Proof proof, String fileExtension) {
        final MainWindow mainWindow = MainWindow.getInstance();
        final KeYFileChooser fc = KeYFileChooser.getFileChooser(
            "Choose filename to save proof", mainWindow.getRecentFiles().getRecentFolders());
        fc.setFileFilter(KeYFileChooser.DEFAULT_FILTER);

        Pair<Path, String> f = fileName(proof, fileExtension);
        final int result = fc.showSaveDialog(mainWindow, f.first.toFile(), f.second);
        Path file = null;
        if (result == JFileChooser.APPROVE_OPTION) { // saved
            File selectedFile = fc.getSelectedFile();
            if (selectedFile == null) {
                // the dialog was approved without selecting a file
                return file;
            }
            file = selectedFile.toPath();
            final String filename = file.toAbsolutePath().toString();
            ProofSaver saver;
            if (fc.useCompression()) {
                saver = new GZipProofSaver(proof, filename, KeYConstants.INTERNAL_VERSION);
            } else {
                saver = new ProofSaver(proof, filename, KeYConstants.INTERNAL_VERSION);
            }
            String errorMsg;
            try {
                getMediator().stopInterface(true);
                errorMsg = saver.save();
            } finally {
                getMediator().startInterface(true);
            }
            if (errorMsg != null) {
                mainWindow.notify(
                    new GeneralFailureEvent("Saving Proof failed.\n Error: " + errorMsg));
            } else {
                proof.setProofFile(file);
            }
        }
        return file;
    }

    /**
     * Saves the proof as a bundle, i.e., as a zip archive containing all dependencies (Java
     * sources, classpath and bootclasspath if present, other included key files, e.g., user-defined
     * taclets).
     *
     * @param proof the proof to save
     */
    // GeneralFailureEvent is deprecated; the successor IssueDialog would bypass the configurable
    // notification pipeline (NotificationManager/tasks), so keep the notification event here.
    @SuppressWarnings("deprecation")
    public void saveProofBundle(Proof proof) {
        final MainWindow mainWindow = MainWindow.getInstance();
        final KeYFileChooser fileChooser = KeYFileChooser.getFileChooser(
            "Choose filename to save proof", mainWindow.getRecentFiles().getRecentFolders());
        fileChooser.setFileFilter(KeYFileChooser.PROOF_BUNDLE_FILTER);

        Pair<Path, String> f = fileName(proof, ".zproof");
        final int result = fileChooser.showSaveDialog(mainWindow, f.first.toFile(), f.second);
        if (result == JFileChooser.APPROVE_OPTION) {
            File selectedFile = fileChooser.getSelectedFile();
            if (selectedFile == null) {
                // the dialog was approved without selecting a file
                return;
            }
            final Path file = selectedFile.toPath();
            final ProofSaver saver = new ProofBundleSaver(proof, file);
            final String errorMsg = saver.save();

            if (errorMsg != null) {
                mainWindow.notify(
                    new GeneralFailureEvent("Saving Proof failed.\n Error: " + errorMsg));
            } else {
                proof.setProofFile(file);
            }
        }
    }

    protected static Pair<Path, String> fileName(@Nullable Proof proof, String fileExtension) {
        // TODO: why do we use GUI components here?
        final KeYFileChooser jFC = KeYFileChooser.getFileChooser("Choose filename to save proof");

        Path selectedFile = null;
        Proof currentProof = proof;
        if (currentProof != null) {
            selectedFile = currentProof.getProofFile();
        }
        // Suggest default file name if required
        final String defaultName;
        if (selectedFile == null) {
            if (currentProof == null) {
                // the default name is always derived from the proof's name
                throw new NullPointerException("No proof to derive a default file name from.");
            }
            // Remove space
            var name = currentProof.name().toString();
            var prefix = "Taclet: ";
            if (name.startsWith(prefix)) {
                name = "Taclet:" + name.substring(prefix.length());
            }
            defaultName = MiscTools.toValidFileName(name) + fileExtension;
            selectedFile = new File(jFC.getCurrentDirectory(), defaultName).toPath();
        } else if (selectedFile.toString().endsWith(".proof") && fileExtension.equals(".proof")) {
            Path namePath = selectedFile.getFileName();
            if (namePath == null) {
                // the selected proof file always has a name
                throw new NullPointerException("No file name for the selected proof file.");
            }
            defaultName = namePath.toString();
        } else {
            if (currentProof == null) {
                // the default name is always derived from the proof's name
                throw new NullPointerException("No proof to derive a default file name from.");
            }
            String proofName = currentProof.name().toString();
            if (proofName.endsWith(".key")) {
                proofName = proofName.substring(0, proofName.lastIndexOf(".key"));
            } else if (proofName.endsWith(".proof")) {
                proofName = proofName.substring(0, proofName.lastIndexOf(".proof"));
            }
            defaultName = MiscTools.toValidFileName(proofName) + fileExtension;
            Path parent = selectedFile.getParent();
            if (parent == null) {
                // the selected proof file always resides in a directory
                throw new NullPointerException("No parent directory for the selected proof file.");
            }
            selectedFile = parent.resolve(defaultName);
        }
        return new Pair<>(selectedFile, defaultName);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void proofDisposing(final ProofDisposedEvent e) {
        super.proofDisposing(e);
        // Remove proof from user interface
        ThreadUtilities.invokeAndWait(() -> mainWindow.getProofList().removeProof(e.getSource()));
    }

    @Override
    public boolean selectProofObligation(InitConfig initConfig) {
        return ProofManagementDialog.showInstance(initConfig);
    }

    @Override
    public void registerProofAggregate(ProofAggregate pa) {
        super.registerProofAggregate(pa);
        getMediator().fireProofLoaded(pa.getFirstProof());
        mainWindow.addProblem(pa);
        mainWindow.setStandardStatusLine();
    }

    @Override
    public void loadingStarted(AbstractProblemLoader loader) {
        getMediator().stopInterface(true);
        super.loadingStarted(loader);
    }

    /**
     * Notifies the environment about a finished loading process.
     *
     * @param loader the loader.
     * @param poContainer the loaded proof obligations, or {@code null} if the file contains no
     *        proof obligation.
     * @param proofList the created proofs, or {@code null} if none were created.
     * @param result the replay result, or {@code null} if nothing was replayed.
     *
     *        <p>
     *        The parameters must be nullable because the {@code UserInterfaceControl} contract
     *        allows loading procedures without proofs. The super implementation only dereferences
     *        the container when a proof list is present, in which case the loader always provided
     *        it (see {@code AbstractProblemLoader.load}), and it ignores the replay result
     *        entirely; the checker cannot see those two facts, so the argument passing is
     *        suppressed with a scoped key.
     */
    @SuppressWarnings("argument.type.incompatible")
    @Override
    public void loadingFinished(AbstractProblemLoader loader,
            @Nullable LoadedPOContainer poContainer, @Nullable ProofAggregate proofList,
            @Nullable ReplayResult result) throws ProblemLoaderException {
        super.loadingFinished(loader, poContainer, proofList, result);
        if (proofList != null) {
            if (result != null) {
                if ("".equals(result.getStatus())) {
                    this.resetStatus(this);
                } else {
                    this.reportStatus(this, result.getStatus());
                }
                if (result.hasErrors()) {
                    throw new ProblemLoaderException(loader,
                        "The proof could only be loaded partially: " + result.getErrorList().size()
                            + " rule application(s) could not be replayed (see the list below).",
                        result.getErrorList());
                }
            }
        }
        getMediator().resetNrGoalsClosedByHeuristics();
        if (poContainer != null && poContainer.getProofOblInput() instanceof KeYUserProblemFile) {
            ((KeYUserProblemFile) poContainer.getProofOblInput()).close();
        }
    }



    /*
     * Demoted from a doc comment: it documents a commented-out method, so it must not be a
     * javadoc comment (otherwise javac reports a dangling-doc-comment lint warning).
     * Loads the given location and returns all required references as {@link KeYEnvironment} with
     * KeY's {@link MainWindow}.
     *
     * @param location The location to load.
     *
     * @param classPaths The class path entries to use.
     *
     * @param bootClassPath The boot class path to use.
     *
     * @param includes Optional includes to consider.
     *
     * @param makeMainWindowVisible Make KeY's {@link MainWindow} visible if it is not already
     * visible?
     *
     * @return The {@link KeYEnvironment} which contains all references to the loaded location.
     *
     * @throws ProblemLoaderException Occurred Exception
     */
    // public static KeYEnvironment<WindowUserInterfaceControl> loadInMainWindow(File location,
    // List<File> classPaths,
    // File bootClassPath,
    // List<File> includes,
    // boolean makeMainWindowVisible) throws ProblemLoaderException {
    // return loadInMainWindow(null, location, classPaths, bootClassPath, includes, false,
    // makeMainWindowVisible);
    // }

    /**
     * Loads the given location and returns all required references as {@link KeYEnvironment} with
     * KeY's {@link MainWindow}.
     *
     * @param profile The {@link Profile} to use.
     * @param location The location to load.
     * @param classPaths The class path entries to use.
     * @param bootClassPath The boot class path to use.
     * @param includes Optional includes to consider.
     * @param makeMainWindowVisible Make KeY's {@link MainWindow} visible if it is not already
     *        visible?
     * @param forceNewProfileOfNewProofs {@code} true {@code AbstractProfile.profileOfNewProofs}
     *        will be used as
     *        {@link Profile} of new proofs, {@code false} {@link Profile} specified by problem file
     *        will be used for new proofs.
     * @return The {@link KeYEnvironment} which contains all references to the loaded location.
     * @throws ProblemLoaderException Occurred Exception
     */
    public static KeYEnvironment<WindowUserInterfaceControl> loadInMainWindow(Profile profile,
            Path location, List<Path> classPaths, Path bootClassPath, List<Path> includes,
            boolean forceNewProfileOfNewProofs, boolean makeMainWindowVisible)
            throws ProblemLoaderException {
        MainWindow main = MainWindow.getInstance();
        if (makeMainWindowVisible && !main.isVisible()) {
            main.setVisible(true);
        }
        AbstractProblemLoader loader = main.getUserInterface().load(profile, location, classPaths,
            bootClassPath, includes, null, forceNewProfileOfNewProofs, null);
        InitConfig initConfig = loader.getInitConfig();
        if (initConfig == null) {
            // a successfully loaded problem always provides an initial configuration
            throw new NullPointerException("No initial configuration for the loaded location.");
        }
        return new KeYEnvironment<>(main.getUserInterface(), initConfig,
            loader.getProof(), loader.getProofScript(), loader.getResult());
    }

    @Override
    public void notify(NotificationEvent event) {
        mainWindow.notify(event);
    }

    @Override
    public void reportWarnings(ImmutableSet<PositionedString> warnings) {
        SwingUtilities.invokeLater(() -> IssueDialog.showWarningsIfNecessary(mainWindow, warnings));
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public TermLabelVisibilityManager getTermLabelVisibilityManager() {
        return mainWindow.getVisibleTermLabels();
    }

    @Override
    public void showIssueDialog(Collection<PositionedString> issues) {
        final var set = issues.stream()
                .map(it -> new PositionedIssueString(
                    it.text, it.location, ""))
                .collect(Collectors.toSet());
        var dialog = new IssueDialog(mainWindow, "Issues", set, true, null);
        dialog.setVisible(true);
    }

}
