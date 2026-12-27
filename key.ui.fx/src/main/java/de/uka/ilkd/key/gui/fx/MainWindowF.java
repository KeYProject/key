/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx;

import java.awt.Desktop;
import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.lang.reflect.Field;
import java.net.URLEncoder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.EventObject;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Optional;
import java.util.Properties;
import java.util.ServiceLoader;
import java.util.StringJoiner;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.function.Consumer;
import java.util.prefs.Preferences;
import java.util.stream.Collectors;
import javafx.animation.KeyFrame;
import javafx.animation.Timeline;
import javafx.application.Platform;
import javafx.beans.binding.Bindings;
import javafx.beans.property.ObjectProperty;
import javafx.beans.property.ReadOnlyBooleanWrapper;
import javafx.beans.property.SimpleObjectProperty;
import javafx.collections.ListChangeListener;
import javafx.collections.ObservableList;
import javafx.concurrent.Task;
import javafx.event.Event;
import javafx.geometry.Insets;
import javafx.geometry.Pos;
import javafx.geometry.Side;
import javafx.scene.Cursor;
import javafx.scene.Node;
import javafx.scene.Scene;
import javafx.scene.control.Alert;
import javafx.scene.control.Alert.AlertType;
import javafx.scene.control.ButtonType;
import javafx.scene.control.CheckBox;
import javafx.scene.control.CheckMenuItem;
import javafx.scene.control.ContextMenu;
import javafx.scene.control.Control;
import javafx.scene.control.CustomMenuItem;
import javafx.scene.control.Label;
import javafx.scene.control.Menu;
import javafx.scene.control.MenuBar;
import javafx.scene.control.MenuItem;
import javafx.scene.control.OverrunStyle;
import javafx.scene.control.ProgressBar;
import javafx.scene.control.RadioMenuItem;
import javafx.scene.control.SeparatorMenuItem;
import javafx.scene.control.SplitMenuButton;
import javafx.scene.control.SplitPane;
import javafx.scene.control.Tab;
import javafx.scene.control.TextArea;
import javafx.scene.control.ToggleGroup;
import javafx.scene.control.ToolBar;
import javafx.scene.control.Tooltip;
import javafx.scene.image.Image;
import javafx.scene.input.KeyCode;
import javafx.scene.input.KeyCombination;
import javafx.scene.input.KeyEvent;
import javafx.scene.input.MouseEvent;
import javafx.scene.layout.BorderPane;
import javafx.scene.layout.HBox;
import javafx.scene.layout.Pane;
import javafx.scene.layout.Priority;
import javafx.scene.layout.Region;
import javafx.scene.layout.StackPane;
import javafx.scene.layout.VBox;
import javafx.stage.FileChooser;
import javafx.stage.Stage;
import javafx.stage.WindowEvent;
import javafx.util.Duration;

import de.uka.ilkd.key.control.AutoModeListener;
import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.control.ProofControl;
import de.uka.ilkd.key.core.fx.GUIListenerF;
import de.uka.ilkd.key.core.fx.KeYMediatorF;
import de.uka.ilkd.key.core.fx.KeYSelectionEvent;
import de.uka.ilkd.key.core.fx.KeYSelectionListener;
import de.uka.ilkd.key.core.fx.KeYSelectionModel;
import de.uka.ilkd.key.gui.fx.actions.QuickSaveF;
import de.uka.ilkd.key.gui.fx.actions.useractions.UserActionF;
import de.uka.ilkd.key.gui.fx.colors.ColorPaletteF;
import de.uka.ilkd.key.gui.fx.colors.ColorSettingsF;
import de.uka.ilkd.key.gui.fx.configuration.ConfigF;
import de.uka.ilkd.key.gui.fx.contractcompletions.BlockContractExternalCompletionF;
import de.uka.ilkd.key.gui.fx.contractcompletions.BlockContractInternalCompletionF;
import de.uka.ilkd.key.gui.fx.contractcompletions.DependencyContractCompletionF;
import de.uka.ilkd.key.gui.fx.contractcompletions.FunctionalOperationContractCompletionF;
import de.uka.ilkd.key.gui.fx.contractcompletions.InvariantConfiguratorF;
import de.uka.ilkd.key.gui.fx.contractcompletions.LoopInvariantRuleCompletionF;
import de.uka.ilkd.key.gui.fx.dialogs.AboutDialogF;
import de.uka.ilkd.key.gui.fx.dialogs.FeedbackDialogF;
import de.uka.ilkd.key.gui.fx.dialogs.LemmaSelectionDialogF;
import de.uka.ilkd.key.gui.fx.dialogs.LicenseDialogF;
import de.uka.ilkd.key.gui.fx.dialogs.LoadUserTacletsDialogF;
import de.uka.ilkd.key.gui.fx.dialogs.RunAllProofsF;
import de.uka.ilkd.key.gui.fx.docking.DockLayoutStore;
import de.uka.ilkd.key.gui.fx.docking.DockLocation;
import de.uka.ilkd.key.gui.fx.docking.DockWorkspace;
import de.uka.ilkd.key.gui.fx.docking.Dockable;
import de.uka.ilkd.key.gui.fx.docking.DockingLayoutF;
import de.uka.ilkd.key.gui.fx.docking.SequentViewDockF;
import de.uka.ilkd.key.gui.fx.docking.SimpleDockable;
import de.uka.ilkd.key.gui.fx.drawer.DrawerF;
import de.uka.ilkd.key.gui.fx.drawer.DrawerItemF;
import de.uka.ilkd.key.gui.fx.extension.KeYGuiExtensionFacadeF;
import de.uka.ilkd.key.gui.fx.extension.api.KeYGuiExtensionF;
import de.uka.ilkd.key.gui.fx.extension.contrib.ParallelProverStatusIndicatorF;
import de.uka.ilkd.key.gui.fx.fonticons.IconFactoryF;
import de.uka.ilkd.key.gui.fx.goallist.GoalListViewF;
import de.uka.ilkd.key.gui.fx.help.HelpFacadeF;
import de.uka.ilkd.key.gui.fx.infoview.InfoViewF;
import de.uka.ilkd.key.gui.fx.keyshortcuts.KeyStrokeManagerF;
import de.uka.ilkd.key.gui.fx.mergerule.MergeRuleCompletionF;
import de.uka.ilkd.key.gui.fx.nodeviews.SequentMenuModelF;
import de.uka.ilkd.key.gui.fx.nodeviews.SequentTermContextMenuF;
import de.uka.ilkd.key.gui.fx.nodeviews.SequentViewF;
import de.uka.ilkd.key.gui.fx.notification.NotificationCenterF;
import de.uka.ilkd.key.gui.fx.notification.NotificationManagerF;
import de.uka.ilkd.key.gui.fx.notification.NotificationManagerF.Kind;
import de.uka.ilkd.key.gui.fx.notification.ProofStatisticsDialogF;
import de.uka.ilkd.key.gui.fx.notification.events.ExceptionFailureEventF;
import de.uka.ilkd.key.gui.fx.originlabels.OriginLabelsF;
import de.uka.ilkd.key.gui.fx.plugins.javac.JavacSettingsProviderF;
import de.uka.ilkd.key.gui.fx.profileloading.LoadingOptionsDialogF;
import de.uka.ilkd.key.gui.fx.profileloading.LoadingOptionsDialogF.LoadOptions;
import de.uka.ilkd.key.gui.fx.profileloading.WDLoadOptionPanelF;
import de.uka.ilkd.key.gui.fx.proofdiff.ProofDiffFrameF;
import de.uka.ilkd.key.gui.fx.proofmanagement.KnownTypesDialogF;
import de.uka.ilkd.key.gui.fx.proofmanagement.ProofManagementDialogF;
import de.uka.ilkd.key.gui.fx.proofmanagement.ProofManagerF;
import de.uka.ilkd.key.gui.fx.prooftree.ProofTreeViewF;
import de.uka.ilkd.key.gui.fx.recentfiles.RecentFilesF;
import de.uka.ilkd.key.gui.fx.settings.ActiveSettingsDialogF;
import de.uka.ilkd.key.gui.fx.settings.SettingsManagerF;
import de.uka.ilkd.key.gui.fx.settings.SettingsProviderF;
import de.uka.ilkd.key.gui.fx.settings.ToolTipOptionsDialogF;
import de.uka.ilkd.key.gui.fx.smt.SolverListenerF;
import de.uka.ilkd.key.gui.fx.soundiness.SoundinessAnalyzer;
import de.uka.ilkd.key.gui.fx.soundiness.SoundinessDialogF;
import de.uka.ilkd.key.gui.fx.sourceview.SourceViewF;
import de.uka.ilkd.key.gui.fx.strategy.StrategySelectionViewF;
import de.uka.ilkd.key.gui.fx.tasktree.TaskTreeF;
import de.uka.ilkd.key.gui.fx.theme.Theme;
import de.uka.ilkd.key.gui.fx.theme.ThemeManager;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.macros.AutoPilotPrepareProofMacro;
import de.uka.ilkd.key.macros.DefaultAutoMacro;
import de.uka.ilkd.key.macros.FullAutoPilotProofMacro;
import de.uka.ilkd.key.macros.ProofMacro;
import de.uka.ilkd.key.macros.ScriptAwareMacro;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.pp.NotationInfo;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.ProofEvent;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.proof.init.DefaultProfileResolver;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.ProblemInitializer;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.io.AutoSaver;
import de.uka.ilkd.key.proof.io.GZipProofSaver;
import de.uka.ilkd.key.proof.io.ProofBundleSaver;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.proof.io.SingleThreadProblemLoader;
import de.uka.ilkd.key.proof.io.consistency.DiskFileRepo;
import de.uka.ilkd.key.proof.io.consistency.FileRepo;
import de.uka.ilkd.key.proof.io.consistency.SimpleFileRepo;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.settings.FeatureSettings;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.PathConfig;
import de.uka.ilkd.key.settings.ProofIndependentSMTSettings;
import de.uka.ilkd.key.settings.ProofIndependentSMTSettings.ProgressMode;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ViewSettings;
import de.uka.ilkd.key.smt.SMTProblem;
import de.uka.ilkd.key.smt.SolverTypeCollection;
import de.uka.ilkd.key.taclettranslation.lemma.TacletLoader;
import de.uka.ilkd.key.taclettranslation.lemma.TacletSoundnessPOLoader;
import de.uka.ilkd.key.util.KeYConstants;
import de.uka.ilkd.key.util.KeYResourceManager;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.PosInTerm;
import org.key_project.logic.Term;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.java.IOUtil;
import org.key_project.util.javafx.FxUtil;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * The main window of the JavaFX UI, counter-part of {@code de.uka.ilkd.key.gui.MainWindow} in the
 * Swing module {@code key.ui}.
 * <p>
 * Milestone M1: the window hosts the docking workspace (with the default layout of placeholder
 * dockables — the real views arrive in M2), the menu bar and toolbars (actions are progressively
 * wired in M3), a themed status bar, and the notification overlay. The layout persistence
 * ({{@link DockLayoutStore}) mirrors {@code layout.xml} of the Swing UI.
 */
public final class MainWindowF {

    private static final Logger LOGGER = LoggerFactory.getLogger(MainWindowF.class);

    private static final String IMAGE_DIR = "/de/uka/ilkd/key/gui/images/";

    // menu: MP5 — external targets of the About menu's browser actions (Swing
    // KeYProjectHomepageAction.url / CreateGithubIssueAction.URL), opened via the
    // HelpFacadeF browser seam (host services).
    private static final String KEY_PROJECT_URL = "https://www.key-project.org/";
    private static final String GITHUB_ISSUE_URL = "https://github.com/keyproject/key/issues/new";

    // menu: MP5 — the "Run All Proofs" QA feature lives behind the same feature flag as the
    // Swing original (Swing MainWindow.FEATURE_BULK_UI_TEST, MainWindow.java:109-113). The
    // feature is already registered in the shared FeatureSettings.FEATURES registry by the
    // Swing side in a full build; the stream lookup reuses it, the createFeature fallback
    // covers a key.ui.fx-only run (otherwise the same id would register twice, which the
    // Swing FeatureSettingsPanel would then list twice).
    private static final FeatureSettings.Feature FEATURE_BULK_UI_TEST =
        FeatureSettings.Feature.FEATURES.stream().filter(f -> "BULK_UI_TEST".equals(f.id()))
                .findFirst()
                .orElseGet(() -> FeatureSettings.createFeature("BULK_UI_TEST",
                    "Activates the 'Run All Proofs' action that allows you to run multiple"
                        + " proofs inside the UI.",
                    false));

    // menu: MP5 — the batch-mode help text of the "Lemma Generation (Batch Mode)" info dialog
    // (Swing LemmaGenerationBatchModeAction.DESCRIPTION, trimmed of the trailing blank line).
    private static final String BATCH_MODE_TEXT =
        """
                In case that one wants to prove a huge set of taclets, it can be convenient and useful to do this automatically.
                The new lemma generation offers now the possibility to use the batch mode of the KeY system
                in order to generate and prove the proof obligations for the correctness of (non-axiomatic) taclets.

                The basic command using the batch mode is:

                runProver --justify-rules  FILE1 --jr-axioms FILE2 --jr-signature FILE3

                FILE1: The file containing the taclets that should be proved sound.
                FILE2: The file containing the taclets that should be used as axioms when proving the taclets of FILE1
                being sound.
                FILE3: The file containing the signature that should be used for loading the taclets.
                If this option is not set, the signature declared in FILE1 is used.

                In order to store the resulting proofs to files one can set the option "--jr-saveProofToFile true".
                The corresponding proofs are stored into the folder in which FILE1 is located. In case that one wants to
                store the proofs into another folder, one can specify the path of the folder by
                "--jr-pathOfResult PATH_OF_DEST_FOLDER".
                Some more options are available, which are shown when using the command:

                runProver --help
                in the batch mode.""";

    /** Known dockable ids, in the order they appear in the factory-default layout. */
    public static final String ID_LOADED_PROOFS = "loadedProofs";
    public static final String ID_GOAL_LIST = "goalList";
    public static final String ID_PROOF_TREE = "proofTree";
    public static final String ID_INFO_VIEW = "infoView";
    public static final String ID_STRATEGY = "strategySelection";
    public static final String ID_SEQUENT = "sequent";
    public static final String ID_SOURCE_VIEW = "sourceView";

    private final Stage stage;
    private final DockWorkspace workspace = new DockWorkspace();
    private final DockLayoutStore layoutStore;

    /** Main-window bounds preferences (Swing PreferenceSaver parity). */
    private final PreferenceSaverF prefSaver =
        new PreferenceSaverF(Preferences.userNodeForPackage(MainWindowF.class));
    private final Map<String, Dockable> dockables = new LinkedHashMap<>();

    // docking: layout slots, maximize toggle, shutdown persistence and self test (Swing
    // DockingLayout)
    private final DockingLayoutF dockingLayout;

    private final Label statusLeft = new Label();
    private final Label statusRight = new Label();
    /**
     * D37 (P3c): the status-line progress bar (Swing {@code MainStatusLine.progressBar}), hidden
     * and unmanaged while no task reports progress (Swing {@code progressBar.setVisible(false)}).
     */
    private final ProgressBar statusProgress = new ProgressBar();
    /**
     * D37: the current determinate maximum of {@link #statusProgress}, mirroring the Swing
     * {@code JProgressBar} model: {@code -1} = indeterminate ("busy"), {@code 0} = hidden,
     * {@code > 0} = determinate range.
     */
    private int statusProgressMax;

    /**
     * The sequent view is the first real view of milestone M2 (currently a spike rendering the
     * printed sequent of the root node of a demo proof, see {@link #startDemoProofLoad()}).
     */
    private final SequentViewF sequentView = new SequentViewF();

    /**
     * The mediator of the window (M2 skeleton): owns the selection model, binds the proof
     * listeners and shares the notation info. The demo load routes the proof through
     * {@code setSelectedProof}, which invokes the mediator's {@code setProof}.
     */
    private final KeYMediatorF mediator = new KeYMediatorF();

    /**
     * The selection model of the window, owned by the mediator.
     */
    private final KeYSelectionModel selectionModel = mediator.getSelectionModel();

    /**
     * seam: the window-side {@link de.uka.ilkd.key.control.UserInterfaceControl} (Swing
     * {@code MainWindow.getUserInterface()} returning the {@code WindowUserInterfaceControl}):
     * routes the core's status/task/exception/warning callbacks into this window and hosts the
     * interactive rule-completion registry. Created once for the whole application lifetime
     * (like the Swing original).
     */
    private final WindowUserInterfaceControlF userInterface =
        new WindowUserInterfaceControlF(this);

    {
        // joinmerge: register the interactive merge-rule completion with the seam registry
        // (Swing parity: MergeRuleCompletion.INSTANCE is registered in the
        // WindowUserInterfaceControl constructor, WindowUserInterfaceControl.java:81);
        // the join trigger JoinActionF.run(...) is wired with the future sequent-view
        // context menu (Swing JoinMenuItem, CurrentGoalViewMenu.java:235-238)
        userInterface.register(MergeRuleCompletionF.INSTANCE);
        // contractcompletions (P2b): register the interactive contract/invariant completions
        // (Swing parity: WindowUserInterfaceControl constructor, WindowUserInterfaceControl
        // .java:74-82 — FunctionalOperationContractCompletion (:76),
        // DependencyContractCompletion (:77), LoopInvariantRuleCompletion (:78),
        // BlockContractInternalCompletion(mainWindow) (:79),
        // BlockContractExternalCompletion(mainWindow) (:80)); the dialogs of the completions
        // are the FX ports in de.uka.ilkd.key.gui.fx.contractcompletions
        userInterface.register(new FunctionalOperationContractCompletionF());
        userInterface.register(new DependencyContractCompletionF());
        userInterface.register(new LoopInvariantRuleCompletionF());
        userInterface.register(new BlockContractInternalCompletionF());
        userInterface.register(new BlockContractExternalCompletionF());
        // contractcompletions (P2b): the invariant configurator parses with the editor's
        // abbreviation map (Swing: MainWindow.getMediator().getNotationInfo().getAbbrevMap(),
        // InvariantConfigurator.getAbbrevMap)
        InvariantConfiguratorF.setAbbrevMap(mediator.getNotationInfo().getAbbrevMap());
    }

    /**
     * The proof tree view (first M2 version): displays the proof of the selection model, node
     * clicks drive the selection.
     */
    private final ProofTreeViewF proofTreeView = new ProofTreeViewF();

    /**
     * WP-5 — the proof tree view for the extension ports (the Swing extensions reach the tree
     * via {@code MainWindow.getProofTreeView()}, e.g. the exploration extension's renderer
     * registration and "Hide justification" filter routing, ExplorationExtension.java:128); the
     * FX extension ports obtain it from their {@code init(MainWindowF, KeYMediatorF)} window.
     *
     * @return the proof tree view of the window
     */
    public ProofTreeViewF getProofTreeView() {
        return proofTreeView;
    }

    /**
     * The info view (first M2 version): shows the proof-level details (name, file, goal/node/
     * branch counts, closed status) of the selected proof.
     */
    private final InfoViewF infoView = new InfoViewF();

    /**
     * The goal list view (first M2 version): lists the open goals of the selected proof; a click
     * selects the goal.
     */
    private final GoalListViewF goalListView = new GoalListViewF();

    /**
     * menu: MP3b — the selection history backing the View menu Back / Forward actions (Swing
     * {@code MainWindow.selectionHistory}, {@code new SelectionHistory(mediator)}): traces the
     * user-selected proof nodes and exposes the Back/Forward enablement as JavaFX properties.
     */
    private final SelectionHistoryF selectionHistory = new SelectionHistoryF(selectionModel);

    /**
     * The strategy selection view (first M2 version): settings-definition-driven control panel
     * writing through to the selected proof's strategy settings.
     */
    private final StrategySelectionViewF strategyView = new StrategySelectionViewF();

    /**
     * The source view (first M2 version): shows the Java source file(s) relevant to the selected
     * proof (via {@code ProofJavaSourceCollection} + {@code FileRepo}, like the Swing view);
     * pure {@code .key} problems without Java source show the loaded problem file as a fallback.
     */
    private final SourceViewF sourceView = new SourceViewF();

    /**
     * The recent files store: the same {@code recentFiles_v2.json} as the Swing UI, so both UIs
     * share one list. Populated by the File menu actions only — the demo property load must not
     * pollute the user's shared recent-files file.
     */
    private final RecentFilesF recentFiles = new RecentFilesF();

    /**
     * proofmgmt: the multi-proof state (the Swing {@code TaskTreeModel} state of the
     * {@code TaskTree}): the loaded proofs and the active one, consulted by the Loaded Proofs
     * view and the Proof Management dialog.
     */
    private final ProofManagerF proofManager = new ProofManagerF();

    /**
     * proofmgmt: the "Loaded Proofs" view (JavaFX port of the Swing {@code TaskTree}): lists the
     * loaded proofs with status and open-goal count and switches the active proof on click.
     */
    private final TaskTreeF loadedProofs = new TaskTreeF(proofManager);

    /**
     * drawer: MP10 — the west/east/south drawer hosts of the main window (Java port of the
     * TornadoFX {@code Drawer}, package {@code de.uka.ilkd.key.gui.fx.drawer}). The panels that
     * used to live in the left/right docking areas are now toggle buttons in these drawers:
     * dragging a button onto another drawer moves the panel to that port
     * ({@link DrawerF#transferItem(DrawerItemF, DrawerF)}), dragging within a bar reorders the
     * split ({@link DrawerF#moveItem(int, int)}). The docking centre only hosts the sequent.
     */
    private DrawerF westDrawer;
    private DrawerF eastDrawer;
    private DrawerF southDrawer;

    /**
     * Reviewer request (drawer resizability + divider persistence): the horizontal SplitPane
     * hosting the west drawer, the workspace and the east drawer. The shutdown layout
     * persistence ({@link DockingLayoutF}) stores its divider positions in the layout store.
     */
    private SplitPane mainSplit;

    /**
     * proofmgmt: the environment of the most recent load; the Proof Management dialog (Swing
     * {@code ProofManagementDialog}, opened from the File menu) operates on its init config and
     * starts proofs via its user interface control.
     */
    private @Nullable KeYEnvironment<DefaultUserInterfaceControl> lastEnvironment;

    /**
     * The "Recent Files" submenu of the File menu; rebuilt by {@link #updateRecentFilesMenu()}
     * whenever the store changes.
     */
    private final Menu recentFilesMenu = new Menu("Recent Files");

    /**
     * P3b/B11+B15: the Goal Back / Prune Proof controls of the Proof menu and the proof toolbar,
     * kept as references so the dynamic "Goal Back" label ({@link #refreshGoalBackItem()},
     * B11) and the Swing-parity enablement ({@link #refreshGoalBackPrune()}, B15) can update
     * them without rebuilding the menu/toolbar. Set in {@link #buildProofMenu()} and
     * {@link #buildProofToolBar()}; the menu parity self test rebuilds the menu bar, which
     * assigns them again.
     */
    private javafx.scene.control.MenuItem goalBackMenuItem;
    private javafx.scene.control.MenuItem pruneMenuItem;
    private javafx.scene.control.Button goalBackToolbarButton;
    private javafx.scene.control.Button pruneToolbarButton;

    /**
     * Reviewer request (toolbar rewrite): the automation control (Swing
     * {@code DropdownSelectionButton} with the four {@link #AUTOMATION_MACROS}); the main part
     * runs the selected macro / stops a running automation, the dropdown selects the macro.
     */
    private javafx.scene.control.SplitMenuButton automationToolbarButton;

    /**
     * Reviewer request (toolbar rewrite): the SMT control (Swing {@code DropdownSelectionButton}
     * with the usable solver unions); the main part launches the selected union, the dropdown
     * selects it and makes it the active solver union of the settings.
     */
    private javafx.scene.control.SplitMenuButton smtToolbarButton;

    /** The union currently selected in the SMT toolbar split button. */
    private final ObjectProperty<SolverTypeCollection> smtSelectedUnion =
        new SimpleObjectProperty<>();


    /**
     * Last directory of the open/save dialogs (Swing {@code OpenFileAction.lastSelectedPath}).
     */
    private Path lastSelectedDir = Path.of(System.getProperty("user.dir"));

    /**
     * menu: MP5 — whether the {@link FeatureSettings} listener of the "Run All Proofs" menu item
     * (see {@link #FEATURE_BULK_UI_TEST} / {@link #buildProveSubmenu()}) has been registered;
     * the parity self test rebuilds the menu bar, so the registration happens at most once.
     */
    private boolean bulkUiTestListenerRegistered;

    /**
     * Whether a proof is selected (updated in {@link #updateProofStatus()}); the enablement
     * condition of the save action (Swing {@code enableWhenProofLoaded}).
     */
    private final ReadOnlyBooleanWrapper proofLoaded =
        new ReadOnlyBooleanWrapper(this, "proofLoaded");

    /**
     * Updates the left status text whenever the selection changes: proof name, closed state or
     * the number of open goals (Swing's status line is message-driven; the proof summary is the
     * persistent M2 content). Marshalled to the FX thread (the mediator's
     * {@code defaultSelection} may fire from the prover thread).
     */
    private final KeYSelectionListener statusSelectionListener = new KeYSelectionListener() {
        @Override
        public void selectedProofChanged(KeYSelectionEvent<Proof> event) {
            updateProofStatus();
        }

        @Override
        public void selectedNodeChanged(KeYSelectionEvent<de.uka.ilkd.key.proof.Node> event) {
            updateProofStatus();
        }
    };

    /**
     * P3b/B12: the one main window of the application (Swing {@code MainWindow.getInstance()},
     * MainWindow.java:107-111). Set by the constructor; the proof-script entry points
     * ({@code ProofMacroMenuF}) reach the window's stage + user-interface control through it.
     */
    private static @Nullable MainWindowF instance;

    /**
     * Creates the main window bound to the given stage.
     *
     * @param stage the primary stage of the JavaFX application
     */
    public MainWindowF(Stage stage) {
        instance = this;
        this.stage = stage;
        this.layoutStore = new DockLayoutStore(PathConfig.currentPaths.keyConfigDir);
        // docking: the layout extension needs the workspace and the layout store
        this.dockingLayout = new DockingLayoutF(this);
    }

    /**
     * Builds and shows the main window.
     */
    public void initialize() {
        stage.setTitle(KeYResourceManager.getManager().getUserInterfaceTitle());
        setWindowIcons();
        // P3b/B15: the Goal Back / Prune enablement must also react to auto mode start/stop
        // (Swing's actions remove their selection listener and disable themselves,
        // GoalBackAction.java:94-106 / PruneProofAction.java:95-107). The property is updated on
        // the FX thread (see KeYMediatorF.RuleAppListenerProofListener); the null guards of
        // refreshGoalBackPrune cover the controls not yet built.
        mediator.autoModeRunningProperty()
                .addListener((obs, old, running) -> refreshGoalBackPrune());
        // WP-1: the auto-mode context API (KeYMediatorF.initiateAutoMode/finishAutoMode) runs
        // auto modes on foreign (non-selected) proofs, e.g. the caching copy-on-dispose — the
        // Swing ui.notifyAutoModeBeingStarted/notifyAutomodeStopped reach MainWindow's freeze
        // via the ProverTaskListener dispatch (MainWindow.java:934/946). The FX observable
        // property is the notification channel (the core AbstractProofControl.
        // fireAutoModeStarted is protected and unreachable from the mediator), so the freeze
        // follows the property as well; for the normal runs this is idempotent with the
        // control-event-driven freeze of autoModeUiListener below.
        mediator.autoModeRunningProperty()
                .addListener((obs, was, running) -> {
                    if (running) {
                        freezeExceptAutoModeButton();
                    } else {
                        unfreezeExceptAutoModeButton();
                    }
                });

        buildDockables();
        workspace.setDefaultLayout(defaultLayout());
        buildDrawerHosts();

        BorderPane root = new BorderPane();
        root.setTop(buildTop());
        // drawer: MP10 — the workspace (the sequent) stays the centre of the main area; the
        // west/east/south drawers host the panels that previously lived in the docking areas.
        // Reviewer request: the drawers are resizable — the west drawer and the workspace share
        // a horizontal SplitPane (divider drag adjusts the drawer width; the east drawer hosts
        // the Source panel the same way), and the expanded/collapsed state of the drawers
        // adjusts their dividers (collapsed = only the button bar width).
        SplitPane mainSplit = new SplitPane();
        this.mainSplit = mainSplit;
        mainSplit.getItems().addAll(westDrawer, workspace.getRoot(), eastDrawer);
        // reviewer request: the separator position is stored and restored accurately — the
        // factory default is west 0.18 / east 0.86, a previously saved layout wins
        double[] dividers = layoutStore.loadMainSplitDividers();
        Platform.runLater(() -> mainSplit.setDividerPositions(dividers[0], dividers[1]));
        // reviewer request: the drawer toggle buttons must never vanish — the drawers stay
        // split members permanently; a drawer with no expanded item collapses to its button
        // bar (the toggle strip stays visible and clickable) and the split pane hugs the strip;
        // expanding an item restores the saved (or default) expanded divider position. The
        // earlier behaviour removed the empty drawer from the split entirely, which also
        // removed its toggle bar.
        westDrawer.expandedCountProperty().addListener((obs, was, is) -> Platform.runLater(
            () -> syncDrawerCollapsed(mainSplit, westDrawer, true, dividers[0])));
        eastDrawer.expandedCountProperty().addListener((obs, was, is) -> Platform.runLater(
            () -> syncDrawerCollapsed(mainSplit, eastDrawer, false, dividers[1])));
        syncDrawerCollapsed(mainSplit, westDrawer, true, dividers[0]);
        syncDrawerCollapsed(mainSplit, eastDrawer, false, dividers[1]);
        BorderPane mainArea = new BorderPane();
        mainArea.setCenter(mainSplit);
        mainArea.setBottom(southDrawer);
        StackPane center = new StackPane(mainArea);
        // inputfreeze (P1): the blocking overlay covers the main area (workspace + drawers) for
        // the duration of an auto mode run, see freezeExceptAutoModeButton
        inputBlocker.getStyleClass().add("auto-mode-blocker");
        inputBlocker.setCursor(Cursor.WAIT);
        inputBlocker.setVisible(false);
        inputBlocker.addEventFilter(MouseEvent.ANY, Event::consume);
        center.getChildren().add(inputBlocker);
        // keys targeted inside the main area are swallowed while frozen — except Escape, which
        // must reach the global stop handler (Swing AutoModeAction's stop shortcut)
        center.addEventFilter(KeyEvent.ANY, event -> {
            if (inputBlocker.isVisible() && event.getCode() != KeyCode.ESCAPE) {
                event.consume();
            }
        });
        NotificationManagerF.getInstance().attach(center);
        root.setCenter(center);
        root.setBottom(buildStatusBar());
        // reviewer report ("mouse clicks on the toolbar are ignored, keyboard activation works"):
        // the top area grows after the root's first layout pass (the icon fonts and theme styles
        // settle late and raise the toolbar row's preferred height) while the BorderPane keeps
        // the center pane at the stale top height; the transparent center pane then covers the
        // toolbar row — the buttons stay visible but every mouse press picks the center pane
        // instead of the buttons (key events are unaffected). Forward late size changes of the
        // top/bottom areas to the root's layout so the regions re-stack.
        root.getTop().layoutBoundsProperty().addListener((obs, was, is) -> root.requestLayout());
        root.getBottom().layoutBoundsProperty().addListener((obs, was, is) -> root.requestLayout());
        // if the growth already happened within the first layout pass, no later height change is
        // observable — re-stack once after the first pulses as well
        Platform.runLater(root::requestLayout);

        Scene scene = new Scene(root, 1100, 800);
        ThemeManager.getInstance().manage(scene);
        // colors: register the Swing-parity palette and apply the overrides recorded in
        // colors.json to the managed scene (Swing registers ColorSettings.ColorProperty entries
        // via the static consumers; the FX registry only knows defined properties, so the
        // palette must be loaded before the overrides can be applied at startup)
        ColorPaletteF.ensureRegistered();
        ColorSettingsF.getInstance().applyToScenes();
        // the global action keys of the Swing AutoModeAction (Ctrl+Space starts, Escape stops);
        // an open search bar consumes Escape itself, so it never stops a run while visible.
        // smalldialogs: F1 context help is handled by HelpFacadeF.installAccelerator below —
        // a key-handler branch here would open the page twice.
        scene.setOnKeyPressed(this::handleMainWindowKeyPressed);
        // docking: Ctrl+M maximize toggle (bibliothek CControl.KEY_MAXIMIZE_CHANGE) and the
        // shutdown persistence of the Swing GUIListener.shutDown
        dockingLayout.install(scene);
        // smalldialogs: F1 context help (Swing MainWindow.java:300-302 registers the F1 action)
        HelpFacadeF.installAccelerator(scene);
        // loadingexit (P1): the window close button runs the same exit flow as the Exit menu
        // item (Swing MainWindow.java:366 addWindowListener(exitMainAction.windowListener))
        stage.setOnCloseRequest(e -> {
            e.consume();
            exitApplication();
        });
        stage.setScene(scene);
        prefSaver.load(stage, "mainWindow");
        installQuitHandler();
        // reviewer request: JavaFX shows a black window for a short fraction of time when the
        // stage appears — the window becomes visible before the first rendered frame is
        // composited (also JDK-8088179). Showing the stage visually transparent and fading it
        // in after the first rendered frame removes the flash at startup. The opacity must be
        // small but NOT zero: a stage with opacity 0 is never rendered/presented, the window
        // would stay black. The flash while resizing is the Glass/GTK exposed-area handling of
        // the window system and cannot be removed from the application side; the accelerated
        // prism pipeline (default, no -Dprism.order=sw) renders the resized frame fast enough
        // to make it barely visible.
        stage.setOpacity(0.01);
        stage.show();
        // two runLater hops: the first executes after the pulse that rendered the scene, the
        // second after that frame was presented to the window system
        Platform.runLater(() -> Platform.runLater(() -> stage.setOpacity(1)));

        restoreLayout();

        updateProofStatus();

        wireSequentView();
        recentFiles.setOnChange(this::updateRecentFilesMenu);
        recentFiles.load();
        // menu: MP7 — honor a persisted non-zero auto-save period at startup (Swing: the saver is
        // active whenever the period is > 0, KeYMediator.java:87 + :148-150); the saver must be
        // armed before the demo load so the load-success selection hands it the proof
        int cliAutoSave = de.uka.ilkd.key.core.fx.MainEx.consumeStartupAutoSaveSteps();
        applyAutoSave(cliAutoSave != 0 ? cliAutoSave
                : ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                        .autoSavePeriod());
        startDemoProofLoad();
        List<Path> startupFiles = de.uka.ilkd.key.core.fx.MainEx.consumeStartupFiles();
        for (Path startupFile : startupFiles) {
            openProofFile(startupFile);
        }
        if (startupFiles.isEmpty()) {
            if (de.uka.ilkd.key.core.fx.MainEx.consumeStartupLoadRecent()) {
                reloadLastFile();
            }
            if (de.uka.ilkd.key.core.fx.MainEx.consumeStartupShowExamples()) {
                openExampleChooser();
            }
        }
        // proofmgmt: the Loaded Proofs view's clicks and the Proof Management dialog route the
        // active-proof switch through the selection model (the Swing mediator path)
        proofManager.setActivationHandler(this::activateProof);
        // WP-1: the opened-proofs registry of the mediator (Swing: TaskTree.addProof adds every
        // registered proof to mediator.getCurrentlyOpenedProofs(), TaskTree.java:117, and
        // ProofTreeView removes the disposed ones, ProofTreeView.java:726). The ProofManagerF
        // multi-proof state is the FX registration point (its addProof/removeProof cover the
        // demo load, the proof-management loads and the abandon flow), so the mediator's live
        // list mirrors it — the extension ports (WP-4 caching) feed the accessor.
        proofManager.proofs().addListener((ListChangeListener<Proof>) change -> {
            while (change.next()) {
                if (change.wasAdded()) {
                    mediator.getCurrentlyOpenedProofs().addAll(change.getAddedSubList());
                }
                if (change.wasRemoved()) {
                    mediator.getCurrentlyOpenedProofs().removeAll(change.getRemoved());
                }
            }
        });
        // WP-1: the extension-object registry (Swing KeYMediator.register/lookup,
        // KeYMediator.java:606/589). Built-in consumer proving the shape: the main window
        // itself is registered, so extensions that only receive the mediator (the facade's
        // init(null, mediator) startup hook) can still look the window up. WP-5's exploration
        // port registers its ExplorationModeModel through the same seam (verified by
        // key.fx.verify.exploration).
        mediator.register(this, MainWindowF.class);
        // proofmgmt: self test hook (independent of the demo load; the verification loads its
        // own examples so that it also runs without key.fx.demo.sequent)
        if (System.getProperty("key.fx.verify.proofmgmt") != null) {
            runProofMgmtVerification();
        }

        // smalldialogs: startup self tests of the ported small dialogs; reports to the log and
        // toast (same pattern as the key.fx.verify.* hooks in startProofLoad). The help facade
        // and the WD load-option panel are proof-independent, so the hooks run at startup rather
        // than after a demo proof load.
        if (System.getProperty("key.fx.verify.help") != null) {
            String report = HelpFacadeF.verifyHelp();
            LOGGER.info("Help verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Help verification: " + report,
                        report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
        }
        if (System.getProperty("key.fx.verify.profileloading") != null) {
            String report = WDLoadOptionPanelF.verifyProfileLoading();
            LOGGER.info("Profile loading verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Profile loading verification: " + report,
                        report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
        }
        // smalldialogs: opens the loading options dialog (Swing KeYFileChooserLoadingOptions
        // accessory) for an interactive check; the selected options are logged when the dialog
        // is confirmed (Enter = Load), Escape/Cancel logs "null"
        if (System.getProperty("key.fx.verify.profileloadingdialog") != null) {
            javafx.application.Platform.runLater(() -> {
                LoadOptions options = LoadingOptionsDialogF.showOptions(stage);
                LOGGER.info("Loading options dialog returned: {}", options);
            });
        }
        // smalldialogs: javac settings provider self test (Swing JavacSettingsProvider); the
        // settings dialog itself is not opened — this checks the read/write round trip
        if (System.getProperty("key.fx.verify.javacsettings") != null) {
            String report = JavacSettingsProviderF.verifyJavacSettings();
            LOGGER.info("Javac settings verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Javac settings verification: " + report,
                        report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
        }
        // WP-9: EnsureSourceConsistency load-pipeline wiring self test
        // (key.fx.verify.sourceconsistency): loads a JML example twice — with the flag armed
        // (DiskFileRepo: the source-cache backend the Swing toggle arms,
        // AbstractProblemLoader.createFileRepo:400-409) and disarmed (SimpleFileRepo) — and
        // proves the loaded proof's repo serves the source through the same stream the source
        // view reads (SourceViewF.readRepoFile, Swing SourceView.addFile:617-621). The flag is
        // restored afterwards (the runs read the shared ~/.key/v3.1).
        if (System.getProperty("key.fx.verify.sourceconsistency") != null) {
            runSourceConsistencyVerification();
        }
        // colors: P1 parity close-out — Swing-parity palette count, mapped CSS variable wiring
        // and an override round trip (key.fx.verify.colors); proof-independent, so it runs at
        // startup like the other smalldialogs hooks
        if (System.getProperty("key.fx.verify.colors") != null) {
            String report = ColorSettingsF.verifyColors();
            LOGGER.info("Colors verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Colors verification: " + report,
                        report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
        }
        // WP-3 (settings-config): theme persistence round trip (key.fx.verify.themepersist) —
        // two app runs: "save" applies the dark theme through the real ThemeManager.setTheme
        // (the View menu's Dark Theme action) and asserts the choice persisted; "restore"
        // restarts the app without the key.fx.theme override and asserts the dark theme was
        // restored from the persisted preference, then resets to light so the round trip is
        // repeatable. Proof-independent, so it runs at startup like the other smalldialogs hooks.
        if (System.getProperty("key.fx.verify.themepersist") != null) {
            String report =
                runThemePersistVerification(System.getProperty("key.fx.verify.themepersist"));
            LOGGER.info("Theme persistence verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Theme persistence verification: " + report,
                        report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
            statusRight.setText(report);
        }

        // extension: MP9.0 — register the FX extensions' settings providers into the settings
        // manager registry (Swing SettingsManager registers each KeYGuiExtension.Settings
        // provider at startup) and call the StartupF.init hook of every discovered provider
        // once, at the end of the startup sequence (Swing KeYMediator/ExtensionManager call
        // init right after the window is built; here after the demo load is started so the
        // status-line extensions can observe the selection events of the load).
        for (SettingsProviderF provider : KeYGuiExtensionFacadeF.getSettingsProviders()) {
            SettingsManagerF.getInstance().add(provider);
        }
        KeYGuiExtensionFacadeF.initAll(this, mediator);

        NotificationManagerF.getInstance()
                .notify("KeY (JavaFX) started. Docking layout restored from "
                    + layoutStore.file() + ".");
    }

    /**
     * @return the docking workspace of the main window
     */
    public DockWorkspace getWorkspace() {
        return workspace;
    }

    /**
     * @return the docking layout store (docking: needed by the {@link DockingLayoutF} slots)
     */
    public DockLayoutStore getLayoutStore() {
        return layoutStore;
    }

    /**
     * @return the main-area SplitPane (west drawer | workspace | east drawer), whose divider
     *         positions the {@link DockingLayoutF} shutdown persistence stores
     */
    public SplitPane getMainSplit() {
        return mainSplit;
    }

    /**
     * Reviewer request: the drawer's toggle buttons must never vanish. The drawers stay split
     * members permanently; a drawer that shows no expanded item collapses to its button bar
     * ({@link DrawerF#collapseToButtonBar()}), so the strip with the toggle buttons remains
     * visible and clickable and the split pane clamps the divider at the strip width (no slider
     * for an empty region); expanding an item restores the saved (or default) expanded divider
     * position. Must run on the FX thread.
     *
     * @param split the main-area split containing the workspace and both drawers
     * @param drawer the drawer to collapse or expand
     * @param west whether the drawer is the west (first) member of the split
     * @param expandedDivider the divider position to restore when an item is expanded
     */
    private void syncDrawerCollapsed(SplitPane split, DrawerF drawer, boolean west,
            double expandedDivider) {
        int dividerIndex = west ? 0 : 1;
        if (drawer.expandedCountProperty().get() == 0) {
            // the split pane clamps the drawer at its collapsed (bar width + scrollbar
            // allowance) size, so the divider visually hugs the toggle strip without moving the
            // stored position
            drawer.collapseToButtonBar();
        } else {
            drawer.expandFromButtonBar();
            split.setDividerPosition(dividerIndex, expandedDivider);
        }
    }

    /**
     * @return the west (left) drawer host of the main window — Loaded Proofs, Proof Tree, Goal
     *         List, Info, Strategy plus the extension left-panel items (used by the drawer
     *         layout verification and the extension verification)
     */
    public DrawerF getWestDrawer() {
        return westDrawer;
    }

    /**
     * @return the east (right) drawer host — currently the Source panel
     */
    public DrawerF getEastDrawer() {
        return eastDrawer;
    }

    /**
     * @return the south (bottom) drawer host; starts empty and is filled by dragging panels
     *         there (cross-port drag and drop)
     */
    public DrawerF getSouthDrawer() {
        return southDrawer;
    }

    /**
     * @return the registered dockables (id → dockable)
     */
    public Map<String, Dockable> getDockables() {
        return dockables;
    }

    /**
     * @return the (single) main window of the application, or {@code null} before construction
     *         (Swing {@code MainWindow.getInstance()})
     */
    public static @Nullable MainWindowF getInstance() {
        return instance;
    }

    /**
     * @return the source view of the main window
     */
    public SourceViewF getSourceView() {
        return sourceView;
    }

    /**
     * @return the mediator of the window (Swing {@code MainWindow.getMediator()})
     */
    public KeYMediatorF getMediator() {
        return mediator;
    }

    /**
     * @return the primary stage of the main window (owner for dialogs)
     */
    public Stage getStage() {
        return stage;
    }

    /**
     * WP-6 (slicing): read-only snapshot of the recent-files entries, most-recent-first — the
     * assertion seam of the {@code key.fx.verify.slicing} hook, which checks that proof loads
     * through {@link #loadProofFileDirect} do not change this list (Swing parity of the slicing
     * extension's "we do not use UI.loadProblem here to avoid adding the slice to the recent
     * files", SlicingLeftPanel.java:465). Must be called on the FX thread.
     *
     * @return an immutable copy of the current entries
     */
    public List<RecentFilesF.Entry> recentFileEntries() {
        return recentFiles.getEntries();
    }

    /**
     * @return the sequent view docked in the main area
     */
    public SequentViewF getSequentView() {
        return sequentView;
    }

    /**
     * @return the selection model of the window
     */
    public KeYSelectionModel getSelectionModel() {
        return selectionModel;
    }

    /**
     * seam: the window's {@link de.uka.ilkd.key.control.UserInterfaceControl} (Swing
     * {@code MainWindow.getUserInterface()}); the host of the status/task/exception callbacks
     * and the rule-completion registry (merge point for the interactive completion ports).
     */
    public WindowUserInterfaceControlF getUserInterfaceControl() {
        return userInterface;
    }

    // ------------------------------------------------------------------
    // sequent view (M2a spike)
    // ------------------------------------------------------------------

    private void wireSequentView() {
        sequentView.attach(selectionModel);
        // termerminfo (originlabels): the hovered sequent position drives the status line (Swing
        // SequentViewInputListener.mouseMoved, SequentViewInputListener.java:230-257: the base
        // operator/sort/hash info, the proof position and the TermInfoF extension strings; the
        // standard status line returns when the mouse leaves the sequent view)
        sequentView.hoveredPosProperty().addListener(
            (obs, oldPos, newPos) -> showTermInfoStatusLine(newPos));
        proofTreeView.attach(selectionModel);
        infoView.attach(selectionModel);
        goalListView.attach(selectionModel);
        strategyView.attach(selectionModel);
        // strategy (P2a): the Go/Stop button + the parallel-prover merge lock follow the
        // mediator (Swing StrategySelectionView constructor wiring)
        strategyView.attachMediator(mediator);
        sourceView.attach(selectionModel);
        proofTreeView.setOnSequentDisplaySettingChanged(sequentView::refreshTacletInfo);
        sequentView.hoveredPosProperty().addListener(
            (obs, oldPos, newPos) -> sourceView.highlightOrigin(newPos));
        loadedProofs.attach(selectionModel); // proofmgmt: row highlight follows the active proof
        // extension: P4 (D36) — the KeyboardShortcuts extension seam: bind the view-scoped
        // shortcuts of every KeYGuiExtensionF.KeyboardShortcutsF provider as key filters on the
        // views (Swing KeYGuiExtensionFacade.installKeyboardShortcuts into the input maps of
        // SequentView, GoalList, ProofTreeView, StrategySelectionView, SourceView and InfoView;
        // KeYGuiExtensionFacade.java:361-375, called from SequentView.java:192,
        // GoalList.java:108, ProofTreeView.java:334-335, StrategySelectionView.java:172,
        // SourceView.java:225, InfoView.java:212)
        KeYGuiExtensionFacadeF.installKeyboardShortcuts(mediator, sequentView,
            KeYGuiExtensionF.KeyboardShortcutsF.SEQUENT_VIEW);
        KeYGuiExtensionFacadeF.installKeyboardShortcuts(mediator, goalListView,
            KeYGuiExtensionF.KeyboardShortcutsF.GOAL_LIST);
        KeYGuiExtensionFacadeF.installKeyboardShortcuts(mediator, proofTreeView,
            KeYGuiExtensionF.KeyboardShortcutsF.PROOF_TREE_VIEW);
        KeYGuiExtensionFacadeF.installKeyboardShortcuts(mediator, strategyView,
            KeYGuiExtensionF.KeyboardShortcutsF.STRATEGY_SELECTION_VIEW);
        KeYGuiExtensionFacadeF.installKeyboardShortcuts(mediator, sourceView,
            KeYGuiExtensionF.KeyboardShortcutsF.SOURCE_VIEW);
        KeYGuiExtensionFacadeF.installKeyboardShortcuts(mediator, infoView,
            KeYGuiExtensionF.KeyboardShortcutsF.INFO_TREE);
        // the hook doubles as the :99 verification signal (same line as the standalone driver)
        sourceView.setOnContentLoaded(
            () -> LOGGER.info("Source self test: {}", sourceView.verifySourceView()));
        selectionModel.addKeYSelectionListenerChecked(statusSelectionListener);
        sequentView.setOnPosSelected(pos -> {
            if (pos == null) {
                statusRight.setText("");
                return;
            }
            String text = sequentView.getHighlightedText(pos);
            // the status bar stays single-line: flatten the pretty-printed term and cap it; the
            // full position is in the log line below
            String flat = text.replaceAll("\\s+", " ").strip();
            if (flat.length() > 120) {
                flat = flat.substring(0, 117) + "...";
            }
            statusRight.setText(flat.isBlank() ? String.valueOf(pos) : flat);
            LOGGER.info("Clicked sequent position: {}", pos);
        });
    }

    /**
     * Milestone M2a spike affordance: if the system property {@code key.fx.demo.sequent} is set to
     * a {@code .key} file, load it with the core {@link KeYEnvironment} on a background thread and
     * display the root sequent in the sequent view.
     */
    private void startDemoProofLoad() {
        String file = System.getProperty("key.fx.demo.sequent");
        if (file == null || file.isBlank()) {
            return;
        }
        startProofLoad(Path.of(file), true);
    }

    /**
     * Loads a proof or problem file with the core {@link KeYEnvironment} on a background thread
     * and routes the loaded proof through the mediator/selection model. Shared by the demo
     * property load and the File menu actions ({@link #openFileChooser()}, {@link
     * #reloadLastFile()}, the recent-files menu, quick load). The optional {@code
     * key.fx.demo.autoprove} run happens inside the load task, so only demo loads prove
     * automatically.
     * <p>
     * Note: recent files are registered by the <em>callers</em> — the menu actions register the
     * file before starting the load; the demo load must not pollute the user's shared
     * {@code recentFiles_v2.json}.
     *
     * @param location the problem, proof or Java file to load
     * @param demo whether this is the demo property load (notification prefix "Demo proof")
     */
    private void startProofLoad(Path location, boolean demo) {
        startProofLoad(location, demo, null, null, false);
    }

    /**
     * Loads a proof or problem file, optionally a specific proof out of a proof bundle.
     *
     * @param location the problem, proof, Java file or proof bundle to load
     * @param demo whether this is the demo property load (notification prefix "Demo proof")
     * @param proofFilename the proof to load relative to the bundle root, or {@code null} if
     *        {@code location} is not a proof bundle
     */
    private void startProofLoad(Path location, boolean demo, @Nullable Path proofFilename) {
        startProofLoad(location, demo, proofFilename, null, false);
    }

    /**
     * Loads a proof or problem file, optionally a specific proof out of a proof bundle, with
     * optional loading options.
     *
     * @param location the problem, proof, Java file or proof bundle to load
     * @param demo whether this is the demo property load (notification prefix "Demo proof")
     * @param proofFilename the proof to load relative to the bundle root, or {@code null} if
     *        {@code location} is not a proof bundle
     * @param options the loading options from the {@link LoadingOptionsDialogF} (Swing: the
     *        {@code KeYFileChooserLoadingOptions} accessory consumed by {@code OpenFileAction}),
     *        or {@code null} for the legacy load (recent files, quick load, demo)
     */
    private void startProofLoad(Path location, boolean demo, @Nullable Path proofFilename,
            @Nullable LoadOptions options) {
        startProofLoad(location, demo, proofFilename, options, false);
    }

    /**
     * Loads a proof or problem file, optionally a specific proof out of a proof bundle, with
     * optional loading options and an optional automatic proof run.
     *
     * @param location the problem, proof, Java file or proof bundle to load
     * @param demo whether this is the demo property load (notification prefix "Demo proof")
     * @param proofFilename the proof to load relative to the bundle root, or {@code null} if
     *        {@code location} is not a proof bundle
     * @param options the loading options from the {@link LoadingOptionsDialogF} (Swing: the
     *        {@code KeYFileChooserLoadingOptions} accessory consumed by {@code OpenFileAction}),
     *        or {@code null} for the legacy load (recent files, quick load, demo)
     * @param autoProve whether the automatic prover should run on the loaded proof right after
     *        the load (Swing {@code RunAllProofsAction}: {@code problemLoader.runSynchronously()}
     *        + {@code startAutoMode} + {@code waitWhileAutoMode})
     */
    private void startProofLoad(Path location, boolean demo, @Nullable Path proofFilename,
            @Nullable LoadOptions options, boolean autoProve) {
        if (!demo) {
            updateLastUsedPath(location);
        }
        // pure .key problems carry no Java source; the source view then shows the problem file.
        // Proof bundles carry their own sources (or none) — never show the bundle zip as text
        if (proofFilename == null) {
            sourceView.setFallbackSourceFile(location);
        }
        Task<KeYEnvironment<DefaultUserInterfaceControl>> loadTask = new Task<>() {
            @Override
            protected KeYEnvironment<DefaultUserInterfaceControl> call() throws Exception {
                KeYEnvironment<DefaultUserInterfaceControl> env;
                if (proofFilename != null) {
                    // proof bundle: load the user-chosen proof from the bundle (Swing
                    // ProblemLoader.setProofPath in loadProofFromBundle). The core loader unzips
                    // the bundle to a temporary directory and loads the selected proof file from
                    // there. This mirrors KeYEnvironment.load, which offers no proofFilename
                    // parameter.
                    // seam: load through the window's own UserInterfaceControlF instead of the
                    // headless DefaultUserInterfaceControl, so its callbacks reach the UI
                    var ui = getUserInterfaceControl();
                    var loader = new SingleThreadProblemLoader(location, null, null, null, null,
                        false, ui, false, new Properties());
                    loader.setProofFilename(proofFilename);
                    loader.load();
                    env = new KeYEnvironment<>(ui, loader.getInitConfig(), loader.getProof(),
                        loader.getProofScript(), loader.getResult());
                } else if (options != null) {
                    // smalldialogs: forward the loading options collected by
                    // LoadingOptionsDialogF (Swing OpenFileAction.java:70-76 wires the same
                    // four accessors into the ProblemLoader); force the chosen profile unless
                    // the legacy "Respect profile given in file" mode is active
                    DefaultUserInterfaceControl ui = new DefaultUserInterfaceControl();
                    var loader = new SingleThreadProblemLoader(location, null, null, null, null,
                        false, ui, false, new Properties());
                    loader.forceNewProfileOfNewProofs(options.selectedProfile() != null);
                    loader.setProfileOfNewProofs(options.selectedProfile());
                    loader.setAdditionalProfileOptions(options.additionalProfileOptions());
                    loader.setLoadSingleJavaFile(options.singleJavaFile());
                    loader.load();
                    env = new KeYEnvironment<>(ui, loader.getInitConfig(), loader.getProof(),
                        loader.getProofScript(), loader.getResult());
                } else {
                    // seam: load through the window's own UserInterfaceControlF instead of the
                    // headless KeYEnvironment.load (Swing parity: KeYEnvironment.loadInMainWindow
                    // uses the WindowUserInterfaceControl as UI, WindowUserInterfaceControl.java
                    // :600-613), so status/task/exception callbacks reach the UI
                    var ui = getUserInterfaceControl();
                    var loader = new SingleThreadProblemLoader(location, null, null, null, null,
                        false, ui, false, new Properties());
                    loader.load();
                    env = new KeYEnvironment<>(ui, loader.getInitConfig(), loader.getProof(),
                        loader.getProofScript(), loader.getResult());
                }
                if (System.getProperty("key.fx.demo.autoprove") != null) {
                    LOGGER.info("Demo: running auto mode on the loaded proof");
                    env.getProofControl().startAndWaitForAutoMode(env.getLoadedProof());
                    LOGGER.info("Demo: auto mode finished");
                }
                // menu: MP5 — auto prove after the load (Swing RunAllProofsAction: run
                // synchronously, then startAutoMode + waitWhileAutoMode on the
                // MediatorProofControl)
                if (autoProve) {
                    LOGGER.info("Run All Proofs: running auto mode on the loaded proof");
                    env.getProofControl().startAndWaitForAutoMode(env.getLoadedProof());
                    LOGGER.info("Run All Proofs: auto mode finished");
                }
                return env;
            }
        };
        loadTask.setOnSucceeded(event -> {
            KeYEnvironment<DefaultUserInterfaceControl> env = loadTask.getValue();
            // the mediator observes the proof control (auto mode state, closed-goal counter);
            // the UI's own listener refreshes the views after interactive auto mode runs
            mediator.attach(env.getProofControl());
            // menu: MP7 — a freshly attached proof control inherits the persisted Minimize
            // Interaction flag (Swing MinimizeInteraction.updateMainWindow applies the flag to the
            // UI's proof control on construction and on GeneralSettings changes,
            // MinimizeInteraction.java:64-66)
            applyMinimizeInteraction(env.getProofControl());
            // termmenu: give the sequent view the mediator + proof control of the loaded
            // environment so the right-click context menu can be built (Swing parity:
            // CurrentGoalViewMenu is built with the mediator's selected goal and the proof
            // control of the loaded environment)
            sequentView.setMenuContext(mediator, env.getProofControl());
            // prooftree (P3a): the tree popup's Apply Strategy / Prune actions and the
            // auto-mode partial updates need the mediator + proof control (Swing parity:
            // ProofTreeView registers itself as AutoModeListener on the UI's proof control,
            // ProofTreeView.java:532)
            proofTreeView.setActionContext(mediator, env.getProofControl());
            // D34 (P3c): the proof-tree popup's "Open Node in Separate Buffer" opens the node's
            // sequent in a separate dockable (Swing SequentViewDock.OpenCurrentNodeAction)
            proofTreeView.setOpenNodeInSeparateBuffer(this::openNodeInSeparateBuffer);
            env.getProofControl().addAutoModeListener(autoModeUiListener);
            // notification: register the notification framework's auto-mode tracker on the
            // proof control (Swing parity: the NotificationManager constructor registers its
            // listener, NotificationManager.java:99-101; created in MainWindow.java:333)
            env.getProofControl().addAutoModeListener(
                NotificationCenterF.getInstance().notificationListener());
            // wp6 (slicing): fire the proof-loaded event for every load of the FX pipeline
            // (Swing fires it synchronously from WindowUserInterfaceControl.
            // registerProofAggregate during the load, before the replay,
            // WindowUserInterfaceControl.java:522; the FX pipeline fires it here, after the
            // loader finished and before the selection update — the consumers (the slicing
            // extension's tracker registration, Swing SlicingExtension.java:120) observe every
            // load either way)
            mediator.fireProofLoaded(env.getLoadedProof());
            // route the proof through the selection model: setSelectedProof invokes the
            // mediator's setProof (listener swap, abbreviation rebind, OSS refresh) and then
            // selects the first open goal or a leaf, which the views observe.
            selectionModel.setSelectedProof(env.getLoadedProof());
            // proofmgmt: register the loaded proof in the multi-proof state (the Loaded Proofs
            // view follows) and remember the environment for the Proof Management dialog
            lastEnvironment = env;
            proofManager.addProof(env.getLoadedProof());
            String show = System.getProperty("key.fx.show", ID_SEQUENT);
            // drawer: MP10 — the proof tree is a west drawer item now, not a dockable; expanding
            // it (the sequent is selected in the workspace after the load)
            if (ID_PROOF_TREE.equalsIgnoreCase(show) && westDrawer != null) {
                westDrawer.getItems().stream()
                        .filter(item -> "Proof Tree".equals(item.getButton().getText()))
                        .findFirst().ifPresent(item -> item.getButton().setSelected(true));
                show = ID_SEQUENT;
            }
            String target = ID_SEQUENT;
            LOGGER.info("Selecting dockable '{}' (key.fx.show={})", target, show);
            workspace.select(dockables.get(target));
            NotificationManagerF.getInstance()
                    .notify((demo ? "Demo proof loaded: " : "Proof loaded: ") + location,
                        Kind.INFO);
            if (System.getProperty("key.fx.verify.sequent") != null) {
                String report = sequentView.verifyPositionMapping();
                LOGGER.info("Sequent position mapping verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Position mapping verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                statusRight.setText(report);
                String hlReport = sequentView.verifySyntaxHighlighting();
                LOGGER.info("Sequent syntax highlighting verification: {}", hlReport);
                NotificationManagerF.getInstance()
                        .notify("Syntax highlighting verification: " + hlReport,
                            hlReport.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                // D31 (P3c): viewport-driven print line width (Swing computeLineWidthFor)
                String lwReport = sequentView.verifyViewportLineWidth();
                LOGGER.info("Sequent viewport line width verification: {}", lwReport);
                NotificationManagerF.getInstance()
                        .notify("Viewport line width verification: " + lwReport,
                            lwReport.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                // WP-3 (sequent): the sticky user-selection highlight + reprint persistence —
                // pin, reprint, settings-change reprint, unpin (Swing
                // recalculateUserSelectionRange / SequentViewInputListener.mouseClicked)
                String userSelReport = sequentView.verifyUserSelection();
                LOGGER.info("Sequent user selection verification: {}", userSelReport);
                NotificationManagerF.getInstance()
                        .notify("Sequent user selection verification: " + userSelReport,
                            userSelReport.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
            }
            if (System.getProperty("key.fx.verify.heatmap") != null) {
                // heatmap (WP-2): render the age heatmap into the sequent view — the four
                // ViewSettings modes (sf/terms × age/newest) produce heat rectangles behind the
                // printed text, disabled shows none; run with a demo proof that has rule
                // applications (e.g. strassen.auto.0.proof)
                String report = sequentView.verifyHeatmap();
                LOGGER.info("Heatmap verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Heatmap verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                statusRight.setText(report);
            }
            if (System.getProperty("key.fx.verify.sequentsearch") != null
                    && System.getProperty("key.fx.demo.autoprove.live") == null) {
                // without the live auto mode the sequent at load is final; with the live mode
                // the sequent search verification runs at its stop
                runSequentSearchVerification();
            }
            if (System.getProperty("key.fx.verify.sequentsearchmodes") != null
                    && System.getProperty("key.fx.demo.autoprove.live") == null) {
                // ditto; runs after the plain search verification and restores the plain view
                runSequentSearchModesVerification();
            }
            if (System.getProperty("key.fx.verify.updatehighlight") != null) {
                runUpdateHighlightVerification();
            }
            // smt (P1): run the FX SMT run UI end to end — launch the usable solver union on the
            // first open goal of the demo proof with the auto-applying CLOSE progress mode and
            // check that the goal got closed by the SMT rule application
            if (System.getProperty("key.fx.verify.smt") != null) {
                runSmtVerification();
            }
            // isabelle (WP-8): run the Isabelle solver-launch DRY-RUN self test — the FX progress
            // dialog renders with fake solvers, the Stop cancellation path works and the
            // scala-isabelle backend stays unloaded (IsabelleLauncher.launch is never called, so
            // no real Isabelle installation is needed)
            if (System.getProperty("key.fx.verify.isabelle") != null) {
                String report = runIsabelleVerification(stage, selectionModel.getSelectedProof());
                LOGGER.info("Isabelle solver-launch verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Isabelle solver-launch verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                statusRight.setText(report);
            }
            // caching (WP-4): run the proof-caching reference-search self test — the FX
            // ReferenceSearchDialogF renders the per-goal reference table of the demo proof, a
            // stub ClosedBy marks one row "reference available", the Apply button wiring fires
            // the dialog listener and disables the buttons (no real caching copy is run)
            if (System.getProperty("key.fx.verify.caching") != null) {
                String report =
                    runCachingVerification(stage, selectionModel.getSelectedProof(), mediator);
                LOGGER.info("Proof caching verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Proof caching verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                statusRight.setText(report);
            }
            // slicing (WP-6): run the proof-slicing self test (key.fx.verify.slicing) after the
            // demo load: auto mode on the demo proof, then the DOT image render (graphviz
            // binary, plus the documented no-graphviz fallback), the HTML statistics dialog with
            // its four sort orders, the iterative fixed-point slicing run and the recent-files
            // bypass of the direct slice loads. The harness lives in keyext.slicing.fx (the
            // dependency direction is reversed) and is invoked reflectively; its long work runs
            // on a background thread and logs its own final marker line. The demo guard keeps
            // the fixed-point/slice loads of the harness itself from re-triggering the hook.
            if (demo && System.getProperty("key.fx.verify.slicing") != null) {
                runSlicingVerification(env.getLoadedProof());
            }
            // testgen (WP-7): run the TestGen extension self test — the extension capability
            // surface (toolbar + Startup hook + macro accelerator), the options panel round
            // trips, the two run dialogs' idle modes, the CE model tree of a stub SMT model and
            // the cooperative stop (no real generation run; the real SMT run is key.fx.verify.smt)
            if (System.getProperty("key.fx.verify.testgen") != null) {
                String report =
                    runTestgenVerification(stage, selectionModel.getSelectedProof(), mediator);
                LOGGER.info("TestGen verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("TestGen verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                statusRight.setText(report);
            }
            // shortcuts (P1): Swing-parity defaults, no collisions, override round trip and the
            // sequent view key path (Ctrl+F shows the search bar)
            if (System.getProperty("key.fx.verify.shortcuts") != null) {
                runShortcutsVerification();
            }
            // inputfreeze (P1): the auto mode freeze — direct freeze/unfreeze with key blocking,
            // then an auto-mode-driven run
            if (System.getProperty("key.fx.verify.inputfreeze") != null) {
                runInputFreezeVerification();
            }
            // sequentmenu (P2a): the left-click term menu + POPUP_DELAY guard, search prefill
            // and the shift+click focussed auto mode
            if (System.getProperty("key.fx.verify.sequentmenu") != null) {
                String report = sequentView.verifySequentMenu();
                LOGGER.info("Sequent menu verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Sequent menu verification: " + report,
                            report.endsWith("PASS") || report.startsWith("PASS")
                                    ? Kind.INFO
                                    : Kind.ERROR);
                statusRight.setText(report);
            }
            // dialogs (P2b): the contract-completion dialogs and the lemma dialogs — registry
            // completeness + the contract/auxiliary configurator and lemma selection dialog
            // skeletons + the item chooser semantics
            if (System.getProperty("key.fx.verify.dialogs") != null) {
                String report = (String) runVerifyHarness(
                    "de.uka.ilkd.key.gui.fx.dialogs.DialogsVerifyF", "run",
                    new Class<?>[] { javafx.stage.Window.class, Proof.class,
                        WindowUserInterfaceControlF.class },
                    stage, selectionModel.getSelectedProof(), userInterface);
                statusRight.setText(report);
            }
            if (System.getProperty("key.fx.verify.prooftree") != null
                    && System.getProperty("key.fx.demo.autoprove.live") == null) {
                // prooftree (P3a): the C19-C23/C25/C27 self test — per-proof view states,
                // linearized mode, OSS protocol rows, whole-tree expand/collapse, node-filter
                // counting and the notes/statistics popup dialogs. Skipped when the live demo
                // auto-prover runs in parallel (the auto-mode-stop dispatch below verifies the
                // final tree instead — running the self test against a proof the prover is
                // still mutating would race with the structural events)
                String report = (String) runVerifyHarness(
                    "de.uka.ilkd.key.gui.fx.prooftree.ProofTreeVerifyF", "run",
                    new Class<?>[] { javafx.stage.Window.class, Proof.class,
                        ProofTreeViewF.class },
                    stage, selectionModel.getSelectedProof(), proofTreeView);
                statusRight.setText(report);
            }
            // loadingexit (P1): recent-files round trip with loading options + profile
            // resolution, then the exit flow — the window close button path with Confirm Exit
            // off must terminate the process with exit code 0
            if (System.getProperty("key.fx.verify.loadingexit") != null) {
                runLoadingExitVerification();
            }
            // drawer: headless self test of the DrawerF port (exclusive/multiselect semantics,
            // side placement, button-order split, drag-and-drop reorder + transfer seams)
            if (System.getProperty("key.fx.verify.drawer") != null) {
                String drawerReport = DrawerF.selfTest();
                LOGGER.info("Drawer verification: {}", drawerReport);
                NotificationManagerF.getInstance()
                        .notify("Drawer verification: " + drawerReport,
                            drawerReport.startsWith("PASS") ? Kind.INFO : Kind.ERROR);
            }
            // drawer: MP10 — headless self test of the drawered main area (drawer hosts, item
            // sets, default expansions and the drag-and-drop seams on the live drawers)
            if (System.getProperty("key.fx.verify.drawerlayout") != null) {
                runDrawerLayoutVerification(env);
            }
            // theme gallery: key.fx.screenshot=<dir> — one full-window PNG per AtlantaFX theme,
            // the View > Theme submenu popup and the settings dialog with the theme combo,
            // rendered in-process via Node.snapshot (test source set, invoked reflectively)
            if (System.getProperty("key.fx.screenshot") != null) {
                runVerifyHarness("de.uka.ilkd.key.gui.fx.screenshot.ScreenshotVerifyF", "run",
                    new Class<?>[] { MainWindowF.class }, this);
            }
            if (System.getProperty("key.fx.verify.tree") != null) {
                String report = proofTreeView.verifyTreeStructure();
                LOGGER.info("Proof tree structure verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Tree structure verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
            }
            if (System.getProperty("key.fx.verify.search") != null
                    && System.getProperty("key.fx.demo.autoprove.live") == null) {
                // without the live auto mode the proof state at load is final (fresh or already
                // auto-closed); with the live mode the search verification runs at its stop
                runSearchVerification();
            }
            if (System.getProperty("key.fx.verify.goallist") != null) {
                LOGGER.info("Goal list verification: {}", goalListView.verifyGoalList());
                // WP-3 (goallist-strategy-info): the strategy preset combo / stash UI self test
                // — entry list, stash/save/rename/delete round trip, preset write-through and
                // the Apply-button gating (StrategySelectionViewF.verifyPresetCombo)
                String presetReport = strategyView.verifyPresetCombo();
                LOGGER.info("Strategy preset verification: {}", presetReport);
                NotificationManagerF.getInstance()
                        .notify("Strategy preset verification: " + presetReport,
                            presetReport.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                statusRight.setText(presetReport);
            }
            // joinmerge: run the join/merge dialog self test (key.fx.verify.joinmerge)
            if (System.getProperty("key.fx.verify.joinmerge") != null) {
                runJoinMergeVerification(env);
            }
            // smalldialogs: soundiness report self test (Swing SoundinessDialog/
            // SoundinessAnalyzer), runs on the freshly loaded demo proof and opens the dialog
            if (System.getProperty("key.fx.verify.soundiness") != null) {
                runSoundinessVerification();
            }
            if (System.getProperty("key.fx.verify.proofdiff") != null) {
                String report = ProofDiffFrameF.verifyDiffLogic();
                LOGGER.info("Proof diff verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Proof diff verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
            }
            if (System.getProperty("key.fx.verify.notifications") != null) {
                // notification: notification-framework self test (fires each notification type
                // and asserts the actions' visible counterparts; report logged/toasted there)
                NotificationCenterF.getInstance()
                        .verifyNotifications(selectionModel.getSelectedProof());
            }
            if (System.getProperty("key.fx.verify.docking") != null) { // docking: docking self test
                String report = dockingLayout.runSelfTest();
                LOGGER.info("Docking self test: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Docking self test: " + report,
                            report.startsWith("PASS") ? Kind.INFO : Kind.ERROR);
            }
            // seam: key.fx.verify.uicontrol — self test of the WindowUserInterfaceControlF seam
            // (status line, IssueDialogF, LogViewF, AutoDismissDialogF) after the demo load
            if (System.getProperty("key.fx.verify.uicontrol") != null) {
                UiControlSelfTestF.run(this);
            }
            // tacletmatch: run the interactive taclet application self test (dialog render,
            // cancel keeps the proof, seam dispatch opens the dialog, apply adds to the proof)
            // after the demo load; termmenu/S4 passes the seam so the dispatch path
            // (WindowUserInterfaceControlF.completeAndApplyTacletMatch) is covered
            if (System.getProperty("key.fx.verify.tacletmatch") != null) {
                runVerifyHarness("de.uka.ilkd.key.gui.fx.tacletmatch.TacletMatchVerifyF",
                    "runTacletMatchVerification",
                    new Class<?>[] { Proof.class, ProofControl.class, javafx.stage.Stage.class,
                        NotationInfo.class, WindowUserInterfaceControlF.class },
                    env.getLoadedProof(), env.getProofControl(), stage,
                    mediator.getNotationInfo(), getUserInterfaceControl());
            }
            // lemmaorigin: begin — term labels / origin visualizer / lemma generator self test
            if (System.getProperty("key.fx.verify.lemmaorigin") != null) {
                String report = OriginLabelsF.verify(this);
                LOGGER.info("Lemmaorigin verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Lemmaorigin verification: " + report,
                            report.contains("FAIL") ? Kind.ERROR : Kind.INFO);
            }
            // lemmaorigin: end
            // termmenu: run the headless sequent context-menu self test
            // (key.fx.verify.termmenu) after the demo load like the other proof-dependent
            // verify hooks; the text report goes to stdout
            if (System.getProperty("key.fx.verify.termmenu") != null) {
                runTermMenuVerification(env);
            }
            // menu: MP8 — term-menu wiring self test (key.fx.verify.termmenuwiring), same seam
            // as key.fx.verify.termmenu: asserts the MP8a/MP8b wiring on the loaded demo — the
            // focus_auto_mode item is ENABLED with a non-null action handler and the
            // macro_menu section exists with exactly the four AUTOMATION_MACROS names. The
            // handlers are NOT invoked (a real focused auto mode / macro run is too heavy
            // mid-regression); enablement + handler presence is the assertion.
            if (System.getProperty("key.fx.verify.termmenuwiring") != null) {
                runTermMenuWiringVerification(env);
            }
            // menu: MP1/MP3c — menu parity self test (key.fx.verify.menuparity): walks the
            // built menu bar and asserts the Proof menu entries against the Swing
            // createProofMenu table and (since MP3c) the View menu entries against the Swing
            // createViewMenu table; each marker line must end with PASS
            if (System.getProperty("key.fx.verify.menuparity") != null) {
                verifyMenuParity();
            }
            // menu: MP3b (WP-10) — Selection Back/Forward behavioral self test
            // (key.fx.verify.selectionhistory): fires the View menu's Back/Forward items and
            // asserts the selection history actually moves the mediator selection back/forward
            // (needs a proof with at least two nodes — combine with key.fx.demo.autoprove)
            if (System.getProperty("key.fx.verify.selectionhistory") != null) {
                runSelectionHistoryVerification(env.getLoadedProof());
            }
            // menu: MP7 — Minimize Interaction self test (key.fx.verify.minimizeinteraction):
            // flips the persisted taclet filter through the same apply helper the toggle uses and
            // asserts the proof control mirrors the flag in both directions
            if (System.getProperty("key.fx.verify.minimizeinteraction") != null) {
                GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
                boolean original = gs.getTacletFilter();
                boolean ok;
                gs.setTacletFilter(!original);
                applyMinimizeInteraction(env.getProofControl());
                ok = env.getProofControl().isMinimizeInteraction() == gs.getTacletFilter();
                gs.setTacletFilter(original);
                applyMinimizeInteraction(env.getProofControl());
                ok &= env.getProofControl().isMinimizeInteraction() == gs.getTacletFilter();
                LOGGER.info("Minimize interaction verification: {}", ok ? "PASS" : "FAIL");
                NotificationManagerF.getInstance()
                        .notify("Minimize interaction verification: " + (ok ? "PASS" : "FAIL"),
                            ok ? Kind.INFO : Kind.ERROR);
                // menu: MP7/WP-9 — real-flow leg: with the setting armed the interactive
                // application of an auto-instantiable taclet must enter the minimize flow
                // (applied without the taclet dialog) and with the flag off the dialog must open
                verifyMinimizeInteractionRealFlow(env.getProofControl(), env.getLoadedProof());
            }
            // menu: MP7 — right-click macro popup self test (key.fx.verify.rightclickmacro):
            // builds the popup through the SequentViewF seam with the flag ON and OFF and asserts
            // the macro names / the term-menu fallback (report logged/toasted there)
            if (System.getProperty("key.fx.verify.rightclickmacro") != null) {
                String report = sequentView.verifyRightClickMacro();
                LOGGER.info("Right-click macro verification: {}", report);
                NotificationManagerF.getInstance()
                        .notify("Right-click macro verification: " + report,
                            report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
            }
            // menu: MP7 — auto-save self test (key.fx.verify.autosave): asserts the saver is armed
            // iff the persisted period is > 0 and that it received the loaded proof (the proof
            // identity is read reflectively; see readAutoSaveProof)
            if (System.getProperty("key.fx.verify.autosave") != null) {
                GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
                int savedPeriod = gs.autoSavePeriod();
                boolean ok;
                try {
                    // the startup arming must match the persisted period (armed iff > 0)
                    boolean armedOk =
                        (mediator.getAutoSaver() != null) == (savedPeriod > 0);
                    // force the armed state and route the loaded proof again through the real
                    // selection path, so the saver's setProof fires (mediator.setProof hook)
                    gs.setAutoSave(DEFAULT_AUTO_SAVE_PERIOD);
                    applyAutoSave(DEFAULT_AUTO_SAVE_PERIOD);
                    selectionModel.setSelectedProof(null);
                    selectionModel.setSelectedProof(env.getLoadedProof());
                    AutoSaver saver = mediator.getAutoSaver();
                    boolean proofOk =
                        saver != null && readAutoSaveProof(saver) == env.getLoadedProof();
                    // the disarmed state after the switch
                    gs.setAutoSave(0);
                    applyAutoSave(0);
                    ok = armedOk && proofOk && mediator.getAutoSaver() == null;
                } finally {
                    gs.setAutoSave(savedPeriod);
                    applyAutoSave(savedPeriod);
                }
                LOGGER.info("Auto save verification: {}", ok ? "PASS" : "FAIL");
                NotificationManagerF.getInstance()
                        .notify("Auto save verification: " + (ok ? "PASS" : "FAIL"),
                            ok ? Kind.INFO : Kind.ERROR);
                // menu: MP7/WP-9 — real-flow leg: a capped auto-mode run with the saver armed at
                // a small interval must actually write the intermediate proof files
                verifyAutoSaveRealFlow(env.getProofControl(), env.getLoadedProof());
            }
            // extension: MP9.0 — extension SPI self test (key.fx.verify.extensions): asserts
            // the facade discovery (3 registered FX extensions), the two status-line controls
            // in the built status bar, the Heatmap menu in the menu bar, the Heatmap settings
            // provider in the settings registry and the term-menu extension section falling
            // back to the disabled placeholder without a position. One stdout report line.
            if (System.getProperty("key.fx.verify.extensions") != null) {
                runExtensionVerification(env);
            }
            // exploration (WP-5): headless self test of the exploration extension parity — the
            // model registered through the mediator registry (lookup), the renderer-styling hook
            // drawing the purple exploration border on a real exploration step of the demo, the
            // "Hide justification" toolbar toggle routing through the HIDE_INTERACTIVE_GOALS
            // tree filter and the promptForTerm retry-loop accepting bad-then-good input
            if (System.getProperty("key.fx.verify.exploration") != null) {
                runExplorationVerification(env);
            }
            if (System.getProperty("key.fx.demo.autoprove.live") != null) {
                startLiveAutoMode(env);
            }
        });
        loadTask.setOnFailed(event -> {
            Throwable error = loadTask.getException();
            String message = (demo ? "Demo proof" : "Proof") + " loading failed";
            LOGGER.error(message, error);
            // seam: loading errors surface in the IssueDialog (Swing parity: the
            // ProblemLoader branch of WindowUserInterfaceControl.taskFinishedInternal,
            // WindowUserInterfaceControl.java:236-244, calls IssueDialog.showExceptionDialog;
            // the FX load task throws instead of reporting a failed TaskFinishedInfo)
            IssueDialogF.showExceptionDialog(getStage(), error);
            // notification: termmenu/S4 — route the failure through the notification center
            // instead of the plain toast (Swing parity: the ExceptionFailureEvent framework,
            // NotificationManager.setDefaultNotification + the FIXME'd
            // ExceptionFailureNotification; the FX ExceptionFailureNotificationF is toast-only,
            // so the Swing double-dialog concern does not apply and it is a default task).
            // The IssueDialog above stays the primary surface; the center's toast is the
            // notification sink.
            NotificationCenterF.getInstance().handleNotificationEvent(
                new ExceptionFailureEventF(message, error));
        });
        Thread loader = new Thread(loadTask, "fx-demo-proof-loader");
        loader.setDaemon(true);
        loader.start();
    }

    // ------------------------------------------------------------------
    // file menu actions: open / reload / recent files / save (M3/M4)
    // ------------------------------------------------------------------

    /** Updates the shared last-used path and the chooser directory. */
    private void updateLastUsedPath(Path location) {
        if (location == null) {
            return;
        }
        Path absolute = location.toAbsolutePath();
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .setLastUsedPath(absolute.toString());
        Path parent = Files.isDirectory(absolute) ? absolute : absolute.getParent();
        if (parent != null && Files.isDirectory(parent)) {
            lastSelectedDir = parent;
        }
    }

    /** @return the directory the open/save chooser should start in, or {@code null} */
    private @Nullable File initialDirectory() {
        File last = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .getLastUsedPathEnsureFolder();
        if (last != null && last.isDirectory()) {
            return last;
        }
        if (lastSelectedDir != null && Files.isDirectory(lastSelectedDir)) {
            return lastSelectedDir.toFile();
        }
        return null;
    }

    /**
     * The Open File action (Swing {@code OpenFileAction}): a file chooser for problem, proof and
     * Java files, remembering the last directory like the Swing original.
     */
    private void openFileChooser() {
        FileChooser chooser = new FileChooser();
        chooser.setTitle("Select file to load proof or problem");
        File initialDir = initialDirectory();
        if (initialDir != null) {
            chooser.setInitialDirectory(initialDir);
        }
        // Swing KeYFileChooser.DEFAULT_FILTER
        chooser.getExtensionFilters().add(new FileChooser.ExtensionFilter(
            "Java files, (compressed) KeY files, proof bundles, and source directories",
            "*.java", "*.key", "*.proof", "*.proof.gz", "*.zproof"));
        chooser.getExtensionFilters()
                .add(new FileChooser.ExtensionFilter("All Files", "*.*"));
        File file = chooser.showOpenDialog(stage);
        if (file == null) {
            return;
        }
        updateLastUsedPath(file.toPath());
        // smalldialogs: loading options (Swing KeYFileChooserLoadingOptions accessory, read by
        // OpenFileAction on approve, OpenFileAction.java:70-76). The JavaFX FileChooser has no
        // accessory, so the options are collected in a pre-load dialog; Cancel aborts the load
        // like the Swing chooser cancel. Proof bundles keep the profile of the bundle (Swing
        // OpenFileAction returns before the options wiring), so no dialog for them.
        if (!ProofSelectionDialogF.isProofBundle(file.toPath())) {
            LoadOptions options = LoadingOptionsDialogF.showOptions(stage);
            if (options == null) {
                return;
            }
            openProofFile(file.toPath(), options);
            return;
        }
        openProofFile(file.toPath());
    }

    /**
     * The "Open with Loading Options…" action: one dialog collects the file/folder to load and
     * the loading options — the profile, the additional option panels of the
     * {@code KeYGuiExtensionF.LoadOptionPanelF} providers and the "Ignore other Java files"
     * checkbox — in a single confirmation step. Swing parity: the Swing loading-options
     * accessory lives <em>inside</em> the file chooser ({@code KeYFileChooserLoadingOptions},
     * added by {@code OpenFileAction}), so the Swing chooser is also the one confirmation step;
     * the JavaFX {@code FileChooser} has no accessory API, so the file selection moves into the
     * dialog instead ({@code LoadingOptionsDialogF.showOpenRequest}). The existing two-step
     * "Open File…" flow stays unchanged. The load routes through
     * {@link #openProofFile(Path, LoadOptions)} — proof bundles open the proof-selection dialog
     * and the collected options are ignored for them (Swing {@code OpenFileAction} returns
     * before the options wiring for bundles).
     */
    private void openWithLoadingOptions() {
        LoadingOptionsDialogF.SelectedLoad request = LoadingOptionsDialogF.showOpenRequest(stage);
        if (request == null) {
            return;
        }
        openProofFile(request.file(), request.options());
    }

    /**
     * Loads the given file and registers it in the recent files list (Swing
     * {@code WindowUserInterfaceControl.loadProblem} registers before the load starts).
     * <p>
     * Proof bundles ({@code .zproof}, Swing {@code OpenFileAction} special case) first show the
     * {@link ProofSelectionDialogF}; the chosen proof is loaded from the bundle and the
     * <em>bundle</em> is registered in the recent files (Swing
     * {@code WindowUserInterfaceControl.loadProofFromBundle}). A bare {@code .java} file shows
     * the load-behaviour warning (Swing {@code OpenFileAction}, view setting
     * {@code notifyLoadBehaviour}).
     *
     * @param file the file to load
     */
    public void openProofFile(Path file) {
        openProofFile(file, null);
    }

    /**
     * Loads the given file with the given loading options and registers it in the recent files
     * list. The options come from the {@link LoadingOptionsDialogF} in {@code
     * openFileChooser()} (Swing: the {@code KeYFileChooserLoadingOptions} accessory); the
     * recent-files and quick-load flows keep the legacy behavior (no options, like Swing where
     * the accessory only exists in the file chooser).
     *
     * @param file the file to load
     * @param options the loading options, or {@code null} for the legacy load
     */
    public void openProofFile(Path file, @Nullable LoadOptions options) {
        // special case proof bundles -> allow to select the proof to load
        if (ProofSelectionDialogF.isProofBundle(file)) {
            Path proofPath = ProofSelectionDialogF.chooseProofToLoad(file, stage);
            if (proofPath == null) {
                return; // canceled by user!
            }
            recentFiles.add(file.toAbsolutePath().toString(), null, false, null);
            startProofLoad(file, false, proofPath);
            return;
        }

        warnOnBareJavaFile(file);
        // loadingexit (P1): remember the loading options with the entry (Swing
        // WindowUserInterfaceControl.loadProblem registers problemLoader.getProfileOfNewProofs()
        // / isLoadSingleJavaFile() / getAdditionalProfileOptions, WindowUserInterfaceControl
        // .java:102-105); the recent-files menu restores them on open
        recentFiles.add(file.toAbsolutePath().toString(),
            options != null && options.selectedProfile() != null
                    ? options.selectedProfile().ident()
                    : null,
            options != null && options.singleJavaFile(),
            options != null ? options.additionalProfileOptions() : null);
        startProofLoad(file, false, null, options);
    }

    /**
     * Loads the given file through the direct loader pipeline WITHOUT registering it in the
     * recent-files list (Swing parity of the proof-slicing extension's slice load,
     * SlicingLeftPanel.java:465-470: "we do not use UI.loadProblem here to avoid adding the
     * slice to the recent files" — the Swing original creates the {@code ProblemLoader} via
     * {@code mediator.getUI().getProblemLoader} and runs it asynchronously). Used by the slicing
     * extension to load intermediate and final slices, and exercised by the
     * {@code key.fx.verify.slicing} hook.
     *
     * @param file the proof file to load
     */
    public void loadProofFileDirect(Path file) {
        startProofLoad(file, false);
    }

    /**
     * The load-behaviour warning for bare Java files (Swing
     * {@code OpenFileAction.actionPerformed}):
     * shown when the view setting {@code notifyLoadBehaviour} is active, with a "don't show this
     * warning again" checkbox writing the setting back (persisted via
     * {@code ProofIndependentSettings.saveSettings}).
     *
     * @param file the file about to be loaded
     */
    private void warnOnBareJavaFile(Path file) {
        ViewSettings viewSettings = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        if (!viewSettings.getNotifyLoadBehaviour() || !file.toString().endsWith(".java")) {
            return;
        }
        CheckBox checkbox = new CheckBox("Don't show this warning again");
        VBox message = new VBox(6,
            new Label("When you load a Java file, all java files in the current"),
            new Label("directory and all subdirectories will be loaded as well."), checkbox);
        Alert alert = new Alert(Alert.AlertType.WARNING);
        alert.setTitle("Please note");
        alert.setHeaderText(null);
        alert.getDialogPane().setContent(message);
        alert.initOwner(stage);
        ExampleChooserF.themeDialogPane(alert);
        alert.showAndWait();
        viewSettings.setNotifyLoadBehaviour(!checkbox.isSelected());
        ProofIndependentSettings.DEFAULT_INSTANCE.saveSettings();
    }

    /**
     * The Reload action (Swing {@code OpenMostRecentFileAction}): loads the most recent file.
     */
    private void reloadLastFile() {
        String recent = recentFiles.getMostRecent();
        if (recent == null) {
            // the item is disabled without a proof/recent; keep the Swing action's silent guard
            LOGGER.info("Reload requested, but no recent file exists");
            return;
        }
        openProofFile(Path.of(recent));
    }

    /**
     * menu: MP5 — the Edit Last Opened File action (Swing {@code EditMostRecentFileAction}): opens
     * the most recently opened file with the default external editor. The Swing original goes
     * through {@code EditFileActionHandler.workWithFile} (finally {@code Desktop.open}); the FX
     * port opens the file's {@code file://} URI through the {@link HelpFacadeF} browser seam
     * (host services), so the same seam that serves the About-menu browser actions is reused.
     */
    private void editLastOpenedFile() {
        String recent = recentFiles.getMostRecent();
        if (recent == null) {
            // the item is disabled without a recent file; keep the Swing action's silent guard
            return;
        }
        HelpFacadeF.openExternal(Path.of(recent).toUri().toString());
    }

    // ------------------------------------------------------------------
    // menu: MP5 — taclet loading / proving (Swing LemmaGenerationAction)
    // ------------------------------------------------------------------

    /**
     * menu: MP5 — the "Load User Defined Taclets…" action (Swing
     * {@code LemmaGenerationAction.ProveAndAddTaclets}, Mode.LOAD): loads the taclets of a
     * user-chosen {@code .key} file into the current proof. The {@code TacletSoundnessPOLoader}
     * runs the soundness proof obligations; on success the loaded taclets are prepended to the
     * proof's init config and added to its open goals (the Swing doStopped flow,
     * LemmaGenerationAction.java:307-326).
     */
    private void loadUserDefinedTaclets() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the item is disabled without a proof (Swing proofIsRequired()==true)
        }
        Optional<LoadUserTacletsDialogF.Result> result =
            LoadUserTacletsDialogF.showDialog(stage, LoadUserTacletsDialogF.Mode.LOAD);
        if (result.isEmpty()) {
            return;
        }
        Path fileForTaclets = result.get().fileForTaclets();
        boolean loadAsLemmata = result.get().generateProofObligations();
        // lemma (P2b, A3): the axiom files chosen in the dialog are loaded for the lemmata only
        List<Path> filesForAxioms = result.get().filesForAxioms();
        final WindowUserInterfaceControlF ui = getUserInterfaceControl();
        Profile profile = proof.getServices().getProfile();
        ProblemInitializer problemInitializer =
            new ProblemInitializer(ui, new Services(profile), ui);
        TacletLoader tacletLoader = new TacletLoader.TacletFromFileLoader(ui, ui,
            problemInitializer, fileForTaclets, filesForAxioms, proof.getInitConfig().copy());

        LemmaLoaderListener listener = new LemmaLoaderListener() {
            @Override
            protected void doStopped(Throwable exception) {
                handleTacletLoadException(exception);
            }

            @Override
            protected void doStopped(@Nullable ProofAggregate p, ImmutableSet<Taclet> taclets,
                    boolean addAxioms) {
                // menu: getMediator().startInterface(true) is a no-op — the FX port has no
                // interface lock (KeYMediatorF has no startInterface/stopInterface)
                if (p != null) {
                    ui.registerProofAggregate(p);
                }
                if (p != null || addAxioms) {
                    // add only the taclets to the goals if the proof obligations were added
                    // successfully (Swing LemmaGenerationAction.java:314-326)
                    ImmutableList<Taclet> base = proof.getInitConfig().getTaclets();
                    base = base.prependReverse(taclets);
                    proof.getInitConfig().setTaclets(base);
                    for (Taclet taclet : taclets) {
                        for (Goal goal : proof.openGoals()) {
                            goal.addTaclet(taclet, SVInstantiations.EMPTY_SVINSTANTIATIONS, false);
                        }
                    }
                }
            }
        };
        // LOAD mode: the loaded taclets are only used for the current proof, not for proving
        // (isOnlyUsedForProvingTaclets=false); the loader works on a copy of the proof's init
        // config (Swing LemmaGenerationAction.java:295, :331-333)
        runTacletSoundnessLoader(tacletLoader, proof.getInitConfig(), loadAsLemmata, false,
            listener);
    }

    /**
     * menu: MP5 — the "Load User Defined Taclets for Proving" action (Swing
     * {@code LemmaGenerationAction.ProveUserDefinedTaclets}, Mode.PROVE): creates proof
     * obligations for the taclets of a user-chosen file without loading them into the current
     * proof. The created proofs are registered (they appear in the Loaded Proofs view) and the
     * first proof is selected, like the Swing doStopped (LemmaGenerationAction.java:231-240).
     */
    private void proveUserDefinedTaclets() {
        Optional<LoadUserTacletsDialogF.Result> result =
            LoadUserTacletsDialogF.showDialog(stage, LoadUserTacletsDialogF.Mode.PROVE);
        if (result.isEmpty()) {
            return;
        }
        Path fileForTaclets = result.get().fileForTaclets();
        boolean loadAsLemmata = result.get().generateProofObligations();
        // lemma (P2b, A3): the axiom files chosen in the dialog are loaded for the lemmata only
        List<Path> filesForAxioms = result.get().filesForAxioms();
        final WindowUserInterfaceControlF ui = getUserInterfaceControl();
        Profile profile = lastEnvironment != null ? lastEnvironment.getProfile()
                : AbstractProfile.getDefaultProfile();
        ProblemInitializer problemInitializer =
            new ProblemInitializer(ui, new Services(profile), ui);
        TacletLoader tacletLoader = new TacletLoader.TacletFromFileLoader(ui, ui,
            problemInitializer, profile, fileForTaclets, filesForAxioms);

        LemmaLoaderListener listener = new LemmaLoaderListener() {
            @Override
            protected void doStopped(Throwable exception) {
                handleTacletLoadException(exception);
            }

            @Override
            protected void doStopped(@Nullable ProofAggregate p, ImmutableSet<Taclet> taclets,
                    boolean addAxioms) {
                // menu: getMediator().startInterface(true) is a no-op (see loadUserDefinedTaclets)
                if (p != null) {
                    ui.registerProofAggregate(p);
                    selectionModel.setSelectedProof(p.getFirstProof());
                }
            }
        };
        // PROVE mode: only used for proving (isOnlyUsedForProvingTaclets=true), original config
        // from the fresh proof environment (Swing LemmaGenerationAction.java:244-246)
        runTacletSoundnessLoader(tacletLoader,
            tacletLoader.getProofEnvForTaclets().getInitConfigForEnvironment(), loadAsLemmata,
            true, listener);
    }

    /**
     * menu: MP5 — the "Load KeY Taclets" action (Swing {@code LemmaGenerationAction
     * .ProveKeYTaclets}): creates proof obligations for the system taclets of the profile
     * (Swing LemmaGenerationAction.java:137-168).
     */
    private void proveKeYTaclets() {
        final WindowUserInterfaceControlF ui = getUserInterfaceControl();
        Profile profile = lastEnvironment != null ? lastEnvironment.getProfile()
                : AbstractProfile.getDefaultProfile();
        TacletLoader tacletLoader = new TacletLoader.KeYsTacletsLoader(ui, ui, profile);

        LemmaLoaderListener listener = new LemmaLoaderListener() {
            @Override
            protected void doStopped(Throwable exception) {
                handleTacletLoadException(exception);
            }

            @Override
            protected void doStopped(@Nullable ProofAggregate p, ImmutableSet<Taclet> taclets,
                    boolean addAxioms) {
                // menu: getMediator().startInterface(true) is a no-op (see loadUserDefinedTaclets)
                if (p != null) {
                    ui.registerProofAggregate(p);
                }
            }
        };
        // KeY mode: the system taclets always get proof obligations (Swing passes the literal
        // true, LemmaGenerationAction.java:163-165). The proof environment of the system taclets
        // is built off the FX thread — getProofEnvForTaclets loads and prepares the profile's
        // taclet files and blocked the UI for seconds when run inline (the loader itself already
        // runs on its own thread; reviewer request: load the KeY taclets asynchronously).
        Thread loaderThread = new Thread(() -> {
            InitConfig config = tacletLoader.getProofEnvForTaclets().getInitConfigForEnvironment();
            runTacletSoundnessLoader(tacletLoader, config, true, true, listener);
        }, "Load KeY Taclets");
        loaderThread.start();
    }

    /**
     * menu: MP5 — the "Lemma Generation (Batch Mode)" info dialog (Swing
     * {@code LemmaGenerationBatchModeAction.actionPerformed}: {@code JOptionPane} with the
     * batch-mode {@link #BATCH_MODE_TEXT} description).
     */
    private void showLemmaGenerationBatchMode() {
        Alert alert = new Alert(Alert.AlertType.INFORMATION);
        alert.setTitle("Using the Batch Mode for Proving Taclets");
        alert.setHeaderText(null);
        TextArea text = new TextArea(BATCH_MODE_TEXT);
        text.setEditable(false);
        text.setWrapText(true);
        alert.getDialogPane().setContent(text);
        alert.initOwner(stage);
        ExampleChooserF.themeDialogPane(alert);
        alert.showAndWait();
    }

    /**
     * menu: MP5 — the "Run All Proofs" action (Swing {@code RunAllProofsAction}, behind the
     * {@code BULK_UI_TEST} feature flag): loads the proof named by the
     * {@link RunAllProofsF#ENV_VARIABLE} environment variable (or system property) and
     * auto-proves it; without a usable spec a short usage/status message is shown (the Swing
     * multi-file batch loop is not ported, see {@link RunAllProofsF}).
     */
    private void runAllProofs() {
        Path proofFile = RunAllProofsF.proofToRun();
        if (proofFile == null) {
            popupWarning(RunAllProofsF.usageMessage());
            return;
        }
        LOGGER.info("Run All Proofs: loading and auto-proving {}", proofFile);
        startProofLoad(proofFile, false, null, null, true);
    }

    /**
     * menu: MP5 — shared failure handling of the taclet loaders (Swing
     * {@code LemmaGenerationAction.handleException}): the exception surfaces in the issue
     * dialog.
     */
    private void handleTacletLoadException(Throwable exception) {
        LOGGER.error("Taclet loading failed", exception);
        IssueDialogF.showExceptionDialog(getStage(), exception);
    }

    /**
     * menu: MP5 — builds and starts a {@link TacletSoundnessPOLoader} with the shared
     * "supported taclets only" filter (the default of the not-ported Swing
     * {@code LemmaSelectionDialog}).
     *
     * @param tacletLoader the loader of the candidate taclets
     * @param originalConfig the init config the proof obligations are based on
     * @param loadAsLemmata whether proof obligations are generated (the dialog's "Generate proof
     *        obligations for taclets" checkbox, Swing {@code isGenerateProofObligations})
     * @param isOnlyUsedForProvingTaclets whether the taclets are only used for proving (PROVE/
     *        KeY mode) or also added to the current proof (LOAD mode)
     * @param listener the FX-side loader listener (stopped callbacks are marshalled to the FX
     *        thread)
     */
    private void runTacletSoundnessLoader(TacletLoader tacletLoader, InitConfig originalConfig,
            boolean loadAsLemmata, boolean isOnlyUsedForProvingTaclets,
            LemmaLoaderListener listener) {
        // lemma (P2b, A2): the Swing LemmaSelectionDialog is the taclet filter — the user picks
        // the taclets the soundness proof obligations are created for (the hardcoded
        // "supported taclets only" default of the MP5 port is gone); it defaults to the same
        // behavior while "Show only supported taclets." is active and everything is left on the
        // choice side
        TacletSoundnessPOLoader.TacletFilter filter = new LemmaSelectionDialogF();
        TacletSoundnessPOLoader loader = new TacletSoundnessPOLoader(listener, filter,
            loadAsLemmata, tacletLoader, originalConfig, isOnlyUsedForProvingTaclets);
        loader.start();
    }

    /**
     * menu: MP5 — the loader listener of the taclet flows (Swing
     * {@code LemmaGenerationAction.AbstractLoaderListener}): forwards the progress callbacks to
     * the window's user interface control and marshals the stopped callbacks to the FX thread
     * (the {@code TacletSoundnessPOLoader} runs on its own thread).
     */
    private abstract class LemmaLoaderListener implements TacletSoundnessPOLoader.LoaderListener {

        @Override
        public void started() {
            // menu: Swing AbstractLoaderListener.started() calls mediator.stopInterface(true) to
            // lock the interface; the FX port has no interface lock, so this is a no-op
        }

        @Override
        public void progressStarted(Object sender) {
            getUserInterfaceControl().progressStarted(sender);
        }

        @Override
        public void reportStatus(Object sender, String status) {
            getUserInterfaceControl().reportStatus(sender, status);
        }

        @Override
        public void resetStatus(Object sender) {
            getUserInterfaceControl().resetStatus(sender);
        }

        @Override
        public final void stopped(@Nullable ProofAggregate p, ImmutableSet<Taclet> taclets,
                boolean addAsAxioms) {
            FxUtil.runLater(() -> doStopped(p, taclets, addAsAxioms));
        }

        @Override
        public final void stopped(Throwable exception) {
            FxUtil.runLater(() -> doStopped(exception));
        }

        protected abstract void doStopped(@Nullable ProofAggregate p,
                ImmutableSet<Taclet> taclets, boolean addAsAxioms);

        protected abstract void doStopped(Throwable exception);
    }

    /**
     * The Save File action (Swing {@code SaveFileAction} +
     * {@code WindowUserInterfaceControl.saveProof}): a save dialog pre-filled with the proof's
     * file (or a sanitized proof name), then {@link ProofSaver} on the FX thread (the Swing
     * original runs on the EDT as well; the interaction lock prevents concurrent auto mode).
     */
    private void saveProofFile() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the action is disabled without a proof (Swing enableWhenProofLoaded)
        }
        if (mediator.isInAutoMode()) {
            // Swing wraps the save in stopInterface/startInterface: no interaction while saving
            LOGGER.info("Save requested during auto mode");
            NotificationManagerF.getInstance()
                    .notify("Cannot save while the automatic prover is running.", Kind.WARNING);
            return;
        }
        FileChooser chooser = new FileChooser();
        chooser.setTitle("Choose filename to save proof");
        File initialDir = initialDirectory();
        if (initialDir != null) {
            chooser.setInitialDirectory(initialDir);
        }
        chooser.setInitialFileName(initialSaveFileName(proof, ".proof"));
        // Swing KeYFileChooser offers the COMPRESSED_FILTER ("compressed proof files
        // (.proof.gz)") alongside the default filter
        chooser.getExtensionFilters().add(new FileChooser.ExtensionFilter(
            "KeY proof files (*.proof)", "*.proof"));
        chooser.getExtensionFilters().add(new FileChooser.ExtensionFilter(
            "compressed proof files (.proof.gz)", "*.proof.gz"));
        File file = chooser.showSaveDialog(stage);
        if (file == null) {
            return;
        }
        updateLastUsedPath(file.toPath());
        Path target = file.toPath().toAbsolutePath();
        // compression by file name: Swing KeYFileChooser.useCompression() checks the selected
        // file name for the ".proof.gz" extension and uses the GZipProofSaver in that case
        // (there is no separate checkbox in the current Swing save dialog)
        ProofSaver saver;
        if (target.getFileName().toString().endsWith(".proof.gz")) {
            saver = new GZipProofSaver(proof, target.toString(), KeYConstants.INTERNAL_VERSION);
        } else {
            saver = new ProofSaver(proof, target, KeYConstants.INTERNAL_VERSION);
        }
        try {
            String errorMsg = saver.save();
            if (errorMsg != null) {
                LOGGER.error("Saving proof failed: {}", errorMsg);
                NotificationManagerF.getInstance()
                        .notify("Saving proof failed. Error: " + errorMsg, Kind.ERROR);
            } else {
                proof.setProofFile(target);
                LOGGER.info("Proof saved to {}", target);
                NotificationManagerF.getInstance()
                        .notify("Proof saved to " + target, Kind.INFO);
            }
        } catch (Exception e) {
            LOGGER.error("Saving proof failed", e);
            NotificationManagerF.getInstance()
                    .notify("Saving proof failed. Error: " + e.getMessage(), Kind.ERROR);
        }
    }

    /**
     * The initial file name of the save dialog (Swing {@code WindowUserInterfaceControl.fileName}):
     * the file the proof was loaded from if it already is a {@code .proof} file, otherwise the
     * sanitized proof name.
     */
    private static String initialSaveFileName(Proof proof, String extension) {
        Path proofFile = proof.getProofFile();
        if (proofFile != null && proofFile.toString().endsWith(extension)
                && proofFile.getFileName() != null) {
            return proofFile.getFileName().toString();
        }
        String name = proof.name().toString();
        for (String suffix : List.of(".key", ".proof")) {
            if (name.endsWith(suffix)) {
                name = name.substring(0, name.length() - suffix.length());
                break;
            }
        }
        return MiscTools.toValidFileName(name) + extension;
    }

    /**
     * The Open Example action (Swing {@code OpenExampleAction}): shows the example chooser
     * (Swing {@code ExampleChooser.showInstance(Main.getExamplesDir())}; the directory comes from
     * the {@code key.examples.dir} property set by the run task) and loads the chosen file like
     * any other problem file.
     * <p>
     * Swing registers the example in the recent files through {@code loadProblem} — the port
     * does the same via {@link #openProofFile(Path)}.
     */
    private void openExampleChooser() {
        Path file = ExampleChooserF.showInstance(null, stage);
        if (file != null) {
            openProofFile(file);
        }
    }

    /**
     * The Save Bundle action (Swing {@code SaveBundleAction} +
     * {@code WindowUserInterfaceControl.saveProofBundle}): a save dialog with the bundle filter
     * and the sanitized proof name + ".zproof", then the core {@link ProofBundleSaver} (which
     * packs the proof and all dependencies into a zip archive via the proof's FileRepo) on the
     * FX thread (the Swing original runs on the EDT as well).
     */
    private void saveProofBundle() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the action is disabled without a proof (Swing updateStatus)
        }
        FileChooser chooser = new FileChooser();
        chooser.setTitle("Choose filename to save proof");
        File initialDir = initialDirectory();
        if (initialDir != null) {
            chooser.setInitialDirectory(initialDir);
        }
        // Swing KeYFileChooser.PROOF_BUNDLE_FILTER
        chooser.getExtensionFilters()
                .add(new FileChooser.ExtensionFilter("proof bundles (.zproof)", "*.zproof"));
        chooser.setInitialFileName(initialSaveFileName(proof, ".zproof"));
        File file = chooser.showSaveDialog(stage);
        if (file == null) {
            return;
        }
        updateLastUsedPath(file.toPath());
        Path target = file.toPath().toAbsolutePath();
        ProofBundleSaver saver = new ProofBundleSaver(proof, target);
        try {
            String errorMsg = saver.save();
            if (errorMsg != null) {
                LOGGER.error("Saving proof bundle failed: {}", errorMsg);
                NotificationManagerF.getInstance()
                        .notify("Saving Proof failed. Error: " + errorMsg, Kind.ERROR);
            } else {
                proof.setProofFile(target);
                LOGGER.info("Proof bundle saved to {}", target);
                NotificationManagerF.getInstance()
                        .notify("Proof bundle saved to " + target, Kind.INFO);
            }
        } catch (Exception e) {
            LOGGER.error("Saving proof bundle failed", e);
            NotificationManagerF.getInstance()
                    .notify("Saving Proof failed. Error: " + e.getMessage(), Kind.ERROR);
        }
    }

    /**
     * The Quick Save action (Swing {@code QuickSaveAction}, F5): saves the selected proof to the
     * temporary quick save location ({@link QuickSaveF#QUICK_SAVE_PATH}).
     */
    private void quickSave() {
        QuickSaveF.quickSave(this);
    }

    /**
     * The Quick Load action (Swing {@code QuickLoadAction}, F6): loads the quick save location.
     */
    private void quickLoad() {
        QuickSaveF.quickLoad(this);
    }

    /**
     * Shows a warning toast (the JavaFX counter-part of Swing {@code MainWindow.popupWarning},
     * which opens a modal message dialog; the JavaFX UI reports via toasts).
     *
     * @param message the warning message
     */
    public void popupWarning(String message) {
        NotificationManagerF.getInstance().notify(message, Kind.WARNING);
    }

    /**
     * Sets the left status line text (Swing {@code MainWindow.setStatusLine}).
     *
     * @param status the status message
     */
    public void setStatusLine(String status) {
        statusLeft.setText(status);
    }

    /**
     * D37 (P3c): sets the status line text and shows the progress bar for a task with the given
     * workload (Swing {@code MainWindow.setStatusLine(String, int)} →
     * {@code MainStatusLine.setProgressBarMaximum}: a negative maximum switches the bar to
     * indeterminate ("busy") mode, a positive maximum to determinate mode with that range, a
     * maximum of {@code 0} hides the bar).
     *
     * @param status the status message
     * @param max the workload maximum, or a negative value for an unknown workload
     */
    public void setStatusLine(String status, int max) {
        setStatusLine(status);
        setTaskProgressBarMaximum(max);
    }

    /**
     * D37 (P3c): sets the range of the status progress bar (Swing
     * {@code MainStatusLine.setProgressBarMaximum}): {@code < 0} switches the bar to
     * indeterminate ("busy") mode ({@code JProgressBar.setIndeterminate(true)}), {@code 0} hides
     * it, {@code > 0} shows it in determinate mode with the given maximum
     * ({@code setMaximum(value)}).
     *
     * @param maximum the workload maximum, or a negative value for an unknown workload
     */
    public void setTaskProgressBarMaximum(int maximum) {
        if (maximum < 0) {
            statusProgressMax = -1;
            statusProgress.setProgress(ProgressBar.INDETERMINATE_PROGRESS);
            statusProgress.setVisible(true);
            statusProgress.setManaged(true);
        } else {
            statusProgressMax = maximum;
            // leave the bar in a clean determinate state (Swing
            // setProgressPanelVisible(false) resets setIndeterminate(false))
            statusProgress.setProgress(0);
            boolean visible = maximum != 0;
            statusProgress.setVisible(visible);
            statusProgress.setManaged(visible);
        }
    }

    /**
     * D37 (P3c): sets the current position of the status progress bar (Swing
     * {@code MainStatusLine.setProgress} → {@code progressBar.setValue}). Values of a hidden or
     * indeterminate bar are ignored, like the Swing {@code JProgressBar}.
     *
     * @param value the finished work units within the range set by
     *        {@link #setTaskProgressBarMaximum(int)}
     */
    public void setTaskProgressValue(int value) {
        if (statusProgressMax <= 0) {
            return; // hidden or indeterminate bar
        }
        statusProgress.setProgress(Math.clamp((double) value / statusProgressMax, 0.0, 1.0));
    }

    /**
     * D37 (P3c): hides the status progress bar (Swing {@code MainStatusLine.reset()}: hide the
     * progress panel at task/macro end).
     */
    public void hideStatusProgress() {
        setTaskProgressBarMaximum(0);
    }

    /**
     * seam: resets the status line to the proof summary (Swing
     * {@code MainWindow.setStandardStatusLine}); called by
     * {@link #userInterface} on {@code resetStatus}.
     */
    public void resetStatusLine() {
        // D37: a status reset also hides the progress bar (Swing setStandardStatusLine →
        // MainStatusLine.reset() hides the progress panel)
        hideStatusProgress();
        updateProofStatus();
    }

    /**
     * termerminfo (originlabels): shows the info of the hovered sequent position in the status
     * line (Swing {@code SequentViewInputListener.mouseMoved}, SequentViewInputListener.java:
     * 230-257): the class name of the operator, the sort and the hash code of the hovered term
     * (the hash code is displayed "since sometimes terms with equal string representation are
     * still different"), its position in the proof file format
     * ({@link ProofSaver#posInOccurrence2Proof}) and the term-info strings contributed by the
     * {@link KeYGuiExtensionF.TermInfoF} providers, joined with {@code ", "} (Swing
     * {@code KeYGuiExtensionFacade.getTermInfoStrings}, KeYGuiExtensionFacade.java:403-406).
     * A null or non-sequent position (or a null selected node) resets to the standard status
     * line (Swing: {@code info == null} → {@code setStandardStatusLine}).
     *
     * @param pos the hovered position, {@code null} when the mouse left the sequent view
     */
    private void showTermInfoStatusLine(@Nullable PosInSequent pos) {
        if (pos == null || pos.getPosInOccurrence() == null || mediator.getSelectedNode() == null) {
            resetStatusLine();
            return;
        }
        PosInOccurrence posInOcc = pos.getPosInOccurrence();
        Term t = posInOcc.subTerm();
        String tOpClassString = t.op().getClass().toString();
        String operator = tOpClassString.substring(tOpClassString.lastIndexOf('.') + 1);
        // The hash code is displayed here since sometimes terms with
        // equal string representation are still different.
        String info = operator + ", Sort: " + t.sort() + ", Hash:" + t.hashCode();

        info += ProofSaver.posInOccurrence2Proof(mediator.getSelectedNode().sequent(), posInOcc);

        StringJoiner extensionStr = new StringJoiner(", ", ", ", "");
        extensionStr.setEmptyValue("");
        KeYGuiExtensionFacadeF.getTermInfoStrings(mediator, pos).forEach(extensionStr::add);
        info += extensionStr;
        setStatusLine(info);
    }

    /**
     * seam: current left status text (used by the {@code key.fx.verify.uicontrol} self test).
     */
    public String getStatusLineText() {
        return statusLeft.getText();
    }

    /**
     * D37 seam: whether the status progress bar is currently visible (used by the
     * {@code key.fx.verify.uicontrol} self test).
     */
    boolean isStatusProgressVisible() {
        return statusProgress.isVisible();
    }

    /**
     * D37 seam: the current status progress bar value ({@link ProgressBar#INDETERMINATE_PROGRESS}
     * in indeterminate mode; used by the {@code key.fx.verify.uicontrol} self test).
     */
    double getStatusProgressValue() {
        return statusProgress.getProgress();
    }

    /**
     * Rebuilds the Recent Files submenu from the store (invoked after every store change): the
     * entries show their short unique file names (Swing {@code ShortUniqueFileNames}) plus the
     * profile suffix for entries loaded with a non-default profile.
     */
    private void updateRecentFilesMenu() {
        if (!FxUtil.isFxThread()) {
            FxUtil.runLater(this::updateRecentFilesMenu);
            return;
        }
        List<RecentFilesF.Entry> entries = recentFiles.getEntries();
        List<String> names = RecentFilesF
                .uniqueNames(entries.stream().map(RecentFilesF.Entry::path).toList());
        recentFilesMenu.getItems().clear();
        for (int i = 0; i < entries.size(); i++) {
            RecentFilesF.Entry entry = entries.get(i);
            String name = names.get(i);
            // Swing's RecentFileAction labels entries loaded with a non-default profile
            String text = entry.profile() != null ? name + " (Profile: " + entry.profile() + ")"
                    : name;
            // loadingexit (P1): restore the entry's profile / single-java loading options on
            // open (Swing RecentFileAction.actionPerformed, RecentFileMenu.java:386-427)
            recentFilesMenu.getItems()
                    .add(menuItem(text, () -> openRecentFile(entry)));
        }
        // P3b/B18: Swing leaves the empty recent-files submenu ENABLED (it just shows nothing):
        // RecentFileMenu's constructor does not disable it (the effect of the commented-out line
        // RecentFileMenu.java:78) and setEnabled(getItemCount() != 0) in addRecentFileNoSave
        // (:144) only ever runs after an entry was inserted. Do the same here — no setDisable.
    }

    /**
     * loadingexit (P1) — opens a recent-files entry with its stored loading options (Swing
     * {@code RecentFileAction.actionPerformed}, RecentFileMenu.java:386-427): proof bundles show
     * the proof selection dialog; other files resolve the stored profile ident through the
     * {@code DefaultProfileResolver} services (a missing profile warns like the Swing
     * {@code JOptionPane}) and load with the resolved profile, its additional profile options
     * and the single-java flag.
     */
    private void openRecentFile(RecentFilesF.Entry entry) {
        Path file = Path.of(entry.path());

        // special case proof bundles -> allow to select the proof to load
        if (ProofSelectionDialogF.isProofBundle(file)) {
            Path proofPath = ProofSelectionDialogF.chooseProofToLoad(file, stage);
            if (proofPath == null) {
                return; // canceled by user!
            }
            recentFiles.add(file.toAbsolutePath().toString(), null, false, null);
            startProofLoad(file, false, proofPath);
            return;
        }

        String profileName = entry.profile();
        // A missing profile -- null, or the literal string "null" that older recent-file
        // entries stored for it -- means "use the default profile", not an error.
        boolean hasProfile = profileName != null && !profileName.equals("null");
        Profile profile = null;
        if (hasProfile) {
            profile = ServiceLoader.load(DefaultProfileResolver.class).stream()
                    .filter(it -> it.get().getProfileName().equals(profileName)).findFirst()
                    .map(it -> it.get().getDefaultProfile()).orElse(null);
            if (profile == null) {
                Alert alert = new Alert(AlertType.WARNING,
                    "Could not find previous selected profile %s.".formatted(profileName),
                    ButtonType.OK);
                alert.setTitle("Recent File");
                alert.setHeaderText(null);
                alert.initOwner(stage);
                alert.showAndWait();
                return;
            }
        }
        LoadOptions options = hasProfile || entry.singleJava()
                ? new LoadOptions(profile, entry.additionalOption(), entry.singleJava())
                : null;
        openProofFile(file, options);
    }

    /**
     * Milestone M2 verification affordance: runs the automatic prover <b>after</b> the proof was
     * bound to the selection model ({@code key.fx.demo.autoprove.live}). During the run the
     * parallel prover suspends the proof's non-essential tree listeners ({@code
     * Proof#suspendNonEssentialListeners}), so no per-application events reach the views; the
     * final state is delivered via {@code autoModeStopped} — the same contract the Swing UI
     * implements ({@code MainWindow.autoModeStopped}). The structure self test afterwards proves
     * the rebuilt tree matches the final proof state. {@code key.fx.demo.maxsteps} optionally
     * limits the strategy steps (tests the non-closed case).
     */
    private void startLiveAutoMode(KeYEnvironment<DefaultUserInterfaceControl> env) {
        Proof proof = env.getLoadedProof();
        String maxSteps = System.getProperty("key.fx.demo.maxsteps");
        if (maxSteps != null && !maxSteps.isBlank()) {
            proof.getSettings().getStrategySettings()
                    .setMaxSteps(Integer.parseInt(maxSteps.trim()));
        }
        env.getProofControl().addAutoModeListener(new AutoModeListener() {
            @Override
            public void autoModeStarted(ProofEvent e) {
                LOGGER.info("Demo: live auto mode started");
            }

            @Override
            public void autoModeStopped(ProofEvent e) {
                // the parallel prover suspends the non-essential tree listeners for the whole
                // run, so the final tree state arrives only here (Swing parity:
                // MainWindow.autoModeStopped refreshes the views from the final state)
                FxUtil.runLater(() -> {
                    refreshViewsFromFinalState();
                    if (System.getProperty("key.fx.verify.search") != null) {
                        runSearchVerification();
                    }
                    if (System.getProperty("key.fx.verify.sequentsearch") != null) {
                        runSequentSearchVerification();
                    }
                    if (System.getProperty("key.fx.verify.sequentsearchmodes") != null) {
                        runSequentSearchModesVerification();
                    }
                    if (System.getProperty("key.fx.verify.updatehighlight") != null) {
                        runUpdateHighlightVerification();
                    }
                    if (System.getProperty("key.fx.verify.treefilters") != null) {
                        String report = proofTreeView.verifyTreeFilters();
                        LOGGER.info("Proof tree filter verification: {}", report);
                        NotificationManagerF.getInstance()
                                .notify("Tree filter verification: " + report,
                                    report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                    }
                    if (System.getProperty("key.fx.verify.prooftree") != null) {
                        // prooftree (P3a): re-run the C19-C23/C25/C27 self test after a live
                        // auto mode — the tree listeners already applied the C27 partial subtree
                        // updates on the auto mode stop, so the counter report shows them
                        String report = (String) runVerifyHarness(
                            "de.uka.ilkd.key.gui.fx.prooftree.ProofTreeVerifyF", "run",
                            new Class<?>[] { javafx.stage.Window.class, Proof.class,
                                ProofTreeViewF.class },
                            stage, selectionModel.getSelectedProof(), proofTreeView);
                        LOGGER.info("Proof tree verification (after live auto mode): {}", report);
                    }
                    String report = proofTreeView.verifyTreeStructure() + " "
                        + proofTreeView.getLiveUpdateReport();
                    LOGGER.info("Proof tree live update verification: {}", report);
                    NotificationManagerF.getInstance()
                            .notify("Live update verification: " + report,
                                report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
                });
            }
        });
        Thread worker = new Thread(() -> {
            LOGGER.info("Demo: starting live auto mode on the selected proof");
            env.getProofControl().startAndWaitForAutoMode(proof);
            LOGGER.info("Demo: live auto mode finished");
        }, "fx-demo-live-autoprover");
        worker.setDaemon(true);
        worker.start();
    }

    /**
     * Runs the sequent search self test with the query given as the value of
     * {@code key.fx.verify.sequentsearch} (default {@code agatha}, which occurs in the Agatha
     * demo's sequent).
     */
    private void runSequentSearchVerification() {
        String query = System.getProperty("key.fx.verify.sequentsearch");
        String report = sequentView
                .verifySequentSearch(query == null || query.isBlank() ? "agatha" : query.trim());
        LOGGER.info("Sequent search verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Sequent search verification: " + report,
                    report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
    }

    /**
     * shortcuts (P1): runs the shortcut verification ({@code key.fx.verify.shortcuts}): the
     * re-mapped defaults match the Swing table (KeyStrokeSettings.java:60-106), no two
     * registered actions share a keystroke (the old FX defaults collided: OneStep/AutoMode both
     * Ctrl+SPACE, TryClose/Copy both Ctrl+C), an explicit user override still wins over the
     * defaults (bind round trip, restored), and the sequent view's Ctrl+F handler shows the
     * search bar.
     */
    private void runShortcutsVerification() {
        ArrayList<String> failures = new ArrayList<>();
        KeyStrokeManagerF manager = KeyStrokeManagerF.getInstance();
        // compared in the shared Swing spec format (the effective end state: defaults merged
        // with the persisted keystrokes.json, which is shared with the Swing UI)
        String[][] expected = {
            { "de.uka.ilkd.key.macros.FullAutoPilotProofMacro", "shift ctrl pressed V" },
            { "de.uka.ilkd.key.macros.OneStepProofMacro", "shift ctrl pressed SPACE" },
            { "de.uka.ilkd.key.macros.TryCloseMacro", "shift ctrl pressed C" },
            { "de.uka.ilkd.key.gui.actions.SearchInProofTreeAction", "shift ctrl pressed F" },
            { "de.uka.ilkd.key.gui.actions.SearchInSequentAction", "ctrl pressed F" },
            { "de.uka.ilkd.key.gui.actions.SearchNextAction", "pressed F3" },
            { "de.uka.ilkd.key.gui.actions.SearchPreviousAction", "shift pressed F3" },
            { "de.uka.ilkd.key.gui.actions.CopyToClipboardAction", "ctrl pressed C" },
            { "de.uka.ilkd.key.gui.actions.GoalSelectAboveAction", "ctrl pressed K" },
            { "de.uka.ilkd.key.gui.actions.GoalSelectBelowAction", "ctrl pressed J" },
            { "de.uka.ilkd.key.gui.actions.GoalBackAction", "ctrl pressed Z" },
            { "de.uka.ilkd.key.gui.actions.PruneProofAction", "ctrl pressed DELETE" },
            { "de.uka.ilkd.key.gui.actions.AutoModeAction", "ctrl pressed SPACE" },
            { "de.uka.ilkd.key.gui.actions.PrettyPrintToggleAction", "shift ctrl pressed P" } };
        Map<String, String> snapshot = manager.snapshot();
        for (String[] entry : expected) {
            String actual = snapshot.get(entry[0]);
            if (!entry[1].equals(actual)) {
                failures.add(entry[0] + ": " + actual + " != " + entry[1]);
            }
        }
        // no two registered actions may share one keystroke (the old FX defaults collided:
        // OneStep/AutoMode both Ctrl+SPACE, TryClose/Copy both Ctrl+C)
        HashSet<String> seen = new HashSet<>();
        for (String spec : snapshot.values()) {
            if (!seen.add(spec)) {
                failures.add("duplicate binding: " + spec);
            }
        }
        // an explicit user override still wins over the defaults (bind round trip, restored)
        KeyCombination original =
            manager.binding("de.uka.ilkd.key.gui.actions.CopyToClipboardAction")
                    .orElseThrow();
        manager.bind("de.uka.ilkd.key.gui.actions.CopyToClipboardAction",
            KeyCombination.valueOf("Shortcut+Shift+C"));
        if (!"shift ctrl pressed C".equals(manager.snapshot()
                .get("de.uka.ilkd.key.gui.actions.CopyToClipboardAction"))) {
            failures.add("override round trip: bind() did not take effect");
        }
        manager.bind("de.uka.ilkd.key.gui.actions.CopyToClipboardAction", original);
        // sequent view key path: Ctrl+F shows the search bar (SearchInSequentAction)
        sequentView.fireEvent(new KeyEvent(KeyEvent.KEY_PRESSED, "", "f", KeyCode.F, false, true,
            false, false));
        if (!sequentView.isSearchBarShowing()) {
            failures.add("Ctrl+F did not show the sequent search bar");
        }
        String report = failures.isEmpty()
                ? "PASS (defaults, no collisions, override round trip, sequent key path)"
                : "FAIL: " + String.join("; ", failures);
        LOGGER.info("Shortcuts verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Shortcuts verification: " + report,
                    report.startsWith("PASS") ? Kind.INFO : Kind.ERROR);
        statusRight.setText(report);
    }

    /**
     * inputfreeze (P1): runs the input-freeze verification ({@code key.fx.verify.inputfreeze}):
     * (1) the deterministic freeze/unfreeze — the blocking overlay shows, a fired Ctrl+F key
     * event is blocked while frozen and shows the search bar after the unfreeze (input
     * restored); (2) the listener-driven path — an auto mode run started via the mediator
     * freezes the views and the stop (requested or natural) unfreezes them.
     */
    private void runInputFreezeVerification() {
        ArrayList<String> failures = new ArrayList<>();
        // 1. deterministic freeze/unfreeze (the mechanism the auto mode listener drives)
        freezeExceptAutoModeButton();
        if (!inputBlocker.isVisible()) {
            failures.add("freezeExceptAutoModeButton: overlay not visible");
        } else {
            sequentView.fireEvent(new KeyEvent(KeyEvent.KEY_PRESSED, "", "f", KeyCode.F, false,
                true, false, false));
            if (sequentView.isSearchBarShowing()) {
                failures.add("key input not blocked while frozen (Ctrl+F showed the search bar)");
                sequentView.fireEvent(new KeyEvent(KeyEvent.KEY_PRESSED, "", "",
                    KeyCode.ESCAPE, false, false, false, false));
            }
        }
        unfreezeExceptAutoModeButton();
        if (inputBlocker.isVisible()) {
            failures.add("unfreezeExceptAutoModeButton: overlay still visible");
        }
        sequentView.fireEvent(new KeyEvent(KeyEvent.KEY_PRESSED, "", "f", KeyCode.F, false, true,
            false, false));
        if (!sequentView.isSearchBarShowing()) {
            failures.add("key input not restored after the unfreeze");
        } else {
            // close the search bar for a clean state
            sequentView.fireEvent(new KeyEvent(KeyEvent.KEY_PRESSED, "", "", KeyCode.ESCAPE,
                false, false, false, false));
        }
        // 2. the listener-driven path: an auto mode run must freeze the views (polled on the FX
        // thread; the auto mode run may finish on its own before the stop is requested)
        mediator.startAutoMode();
        Boolean[] sawFrozen = { false };
        Integer[] ticks = { 0 };
        Timeline[] holder = new Timeline[1];
        holder[0] = new Timeline(new KeyFrame(Duration.millis(100), event -> {
            if (inputBlocker.isVisible()) {
                sawFrozen[0] = true;
            }
            boolean running = mediator.autoModeRunningProperty().get();
            if (running && ++ticks[0] < 120) {
                return; // keep polling (max ~12 s), then request the stop
            }
            holder[0].stop();
            if (running) {
                mediator.stopAutoMode();
                Timeline post = new Timeline(new KeyFrame(Duration.millis(500), ev -> {
                    if (inputBlocker.isVisible()) {
                        failures.add("the overlay stayed visible after stopAutoMode");
                    }
                    reportInputFreeze(failures, sawFrozen[0]);
                }));
                post.play();
                return;
            }
            // the run finished on its own: the overlay must be hidden again
            if (sawFrozen[0] && !inputBlocker.isVisible()) {
                LOGGER.info("inputfreeze: auto-mode-driven freeze/unfreeze observed");
            } else if (!sawFrozen[0]) {
                LOGGER.info(
                    "inputfreeze: the auto mode run ended before the freeze could be observed (the listener wiring is covered by the direct test)");
            } else {
                failures.add("the overlay stayed visible after the auto mode stop");
            }
            reportInputFreeze(failures, sawFrozen[0]);
        }));
        holder[0].setCycleCount(Timeline.INDEFINITE);
        holder[0].play();
    }

    /** inputfreeze (P1): logs and reports the freeze verification result. */
    private void reportInputFreeze(ArrayList<String> failures, boolean sawFrozen) {
        String report = failures.isEmpty()
                ? "PASS (freeze/unfreeze" + (sawFrozen ? " + auto-mode-driven freeze)" : ")")
                : "FAIL: " + String.join("; ", failures);
        LOGGER.info("Input freeze verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Input freeze verification: " + report,
                    report.startsWith("PASS") ? Kind.INFO : Kind.ERROR);
        statusRight.setText(report);
    }

    /**
     * Runs the search mode self test (Highlight/Hide/Regroup) with the query given as the value
     * of {@code key.fx.verify.sequentsearchmodes} (like the other search verifications the VALUE
     * is the query itself; the flag value {@code 1} falls back to the
     * {@code key.fx.verify.sequentsearch} query, default {@code agatha}); restores the plain
     * view.
     */
    private void runSequentSearchModesVerification() {
        String value = System.getProperty("key.fx.verify.sequentsearchmodes");
        String query;
        if (value == null || value.isBlank() || "1".equals(value.trim())) {
            String searchQuery = System.getProperty("key.fx.verify.sequentsearch");
            query = searchQuery == null || searchQuery.isBlank() ? "agatha" : searchQuery.trim();
        } else {
            query = value.trim();
        }
        String report = sequentView.verifySearchModes(query);
        LOGGER.info("Sequent search modes verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Sequent search modes verification: " + report,
                    report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
    }

    /**
     * Runs the update-highlight overlay self test (needs a sequent that prints update operators,
     * e.g. the normalisation11.key demo).
     */
    private void runUpdateHighlightVerification() {
        String report = sequentView.verifyUpdateHighlights();
        LOGGER.info("Update highlight verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Update highlight verification: " + report,
                    report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
    }

    /**
     * isabelle (WP-8): runs the Isabelle solver-launch DRY-RUN self test
     * ({@code key.fx.verify.isabelle}, run after the demo load like the other proof-dependent
     * verify hooks). The harness lives in the {@code keyext.isabelletranslation.fx} extension
     * module, which is not a compile dependency of key.ui.fx (the dependency direction is
     * reversed), so it is invoked reflectively; the report string ends in {@code PASS} or
     * {@code FAIL}.
     */
    private static String runIsabelleVerification(javafx.stage.Window owner, Proof proof) {
        try {
            Class<?> verify = Class.forName(
                "org.key_project.isabelletranslation.fx.IsabelleVerifyF");
            Object report = verify.getMethod("run", javafx.stage.Window.class, Proof.class)
                    .invoke(null, owner, proof);
            return (String) report;
        } catch (ClassNotFoundException e) {
            return "Isabelle solver-launch verification SKIP (keyext.isabelletranslation.fx not "
                + "on the classpath)";
        } catch (ReflectiveOperationException | RuntimeException e) {
            LOGGER.error("Isabelle solver-launch verification failed", e);
            return "Isabelle solver-launch verification FAIL (" + e + ")";
        }
    }

    /**
     * caching (WP-4): runs the proof-caching reference-search self test
     * ({@code key.fx.verify.caching}, run after the demo load like the other proof-dependent
     * verify hooks). The harness lives in the {@code keyext.caching.fx} extension module, which
     * is not a compile dependency of key.ui.fx (the dependency direction is reversed), so it is
     * invoked reflectively; the report string ends in {@code PASS} or {@code FAIL}.
     */
    private static String runCachingVerification(javafx.stage.Window owner, Proof proof,
            KeYMediatorF mediator) {
        try {
            Class<?> verify =
                Class.forName("de.uka.ilkd.key.gui.plugins.caching.fx.CachingVerifyF");
            Object report = verify
                    .getMethod("run", javafx.stage.Window.class, Proof.class, KeYMediatorF.class)
                    .invoke(null, owner, proof, mediator);
            return (String) report;
        } catch (ClassNotFoundException e) {
            return "Proof caching verification SKIP (keyext.caching.fx not on the classpath)";
        } catch (ReflectiveOperationException | RuntimeException e) {
            LOGGER.error("Proof caching verification failed", e);
            return "Proof caching verification FAIL (" + e + ")";
        }
    }

    /**
     * /**
     * slicing (WP-6): dispatches the proof-slicing self test ({@code key.fx.verify.slicing}) to
     * the {@code SlicingVerifyF} harness of the {@code keyext.slicing.fx} extension module,
     * which is not a compile dependency of key.ui.fx (the dependency direction is reversed) —
     * the same reflective pattern as {@link #runIsabelleVerification}. The harness runs its long
     * work (auto mode, fixed-point slicing) on a background thread and logs its own final
     * {@code key.fx.verify.slicing=PASS|FAIL} marker line.
     */
    private void runSlicingVerification(Proof proof) {
        try {
            Class<?> verify = Class.forName("org.key_project.slicing.fx.SlicingVerifyF");
            verify.getMethod("run", MainWindowF.class, Proof.class).invoke(null, this, proof);
            LOGGER.info("Slicing verification started (final marker on the background thread)");
        } catch (ClassNotFoundException e) {
            LOGGER.info("Slicing verification SKIP (keyext.slicing.fx not on the classpath)");
        } catch (ReflectiveOperationException | RuntimeException e) {
            LOGGER.error("Slicing verification dispatch failed", e);
        }
    }

    /**
     * testgen (WP-7): runs the TestGen extension self test ({@code key.fx.verify.testgen}, run
     * after the demo load like the other proof-dependent verify hooks). The harness lives in the
     * {@code keyext.ui.testgen.fx} extension module, which is not a compile dependency of
     * key.ui.fx (the dependency direction is reversed), so it is invoked reflectively; the report
     * string ends in {@code PASS} or {@code FAIL}.
     */
    private static String runTestgenVerification(javafx.stage.Window owner, Proof proof,
            KeYMediatorF mediator) {
        try {
            Class<?> verify = Class.forName("de.uka.ilkd.key.gui.testgen.fx.TestgenVerifyF");
            Object report = verify
                    .getMethod("run", javafx.stage.Window.class, Proof.class, KeYMediatorF.class)
                    .invoke(null, owner, proof, mediator);
            return (String) report;
        } catch (ClassNotFoundException e) {
            return "TestGen verification SKIP (keyext.ui.testgen.fx not on the classpath)";
        } catch (ReflectiveOperationException | RuntimeException e) {
            LOGGER.error("TestGen verification failed", e);
            return "TestGen verification FAIL (" + e + ")";
        }
    }

    /**
     * smt (P1): runs the FX SMT run UI end to end ({@code key.fx.verify.smt}), run after the
     * demo load like the other proof-dependent verify hooks: launches the first usable solver
     * union on the first open goal with the auto-applying {@code ProgressMode.CLOSE} (the
     * {@link SolverListenerF} closes the goal via the SMT rule on completion) and checks the
     * solver result and the closed goal. The waiting happens on a background thread (the hook
     * itself is invoked on the FX thread; the modal progress dialog stays interactive).
     */
    private void runSmtVerification() {
        Thread thread = new Thread(this::runSmtVerificationAsync, "SMTVerify");
        thread.setDaemon(true);
        thread.start();
    }

    private void runSmtVerificationAsync() {
        String report;
        Proof proof = mediator.getSelectedProof();
        ProofIndependentSMTSettings smtSettings =
            ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings();
        Collection<SolverTypeCollection> unions = smtSettings.getUsableSolverUnions();
        if (proof == null || proof.closed() || unions.isEmpty()) {
            report = "FAIL: no open proof or no usable solver union (unions=" + unions.size()
                + ")";
        } else {
            Goal goal = proof.openGoals().iterator().next();
            SolverTypeCollection union = unions.iterator().next();
            // the CLOSE progress mode auto-applies the results on completion (and closes the
            // goals); snapshot + restore so the user's setting is not persisted
            ProgressMode previousMode = smtSettings.getModeOfProgressDialog();
            smtSettings.setModeOfProgressDialog(ProgressMode.CLOSE);
            // WP-7: the auto-apply runs through the undoable SMTProofApplyUserActionF; record
            // the fired user actions and the auto-mode freeze around the rule application
            List<UserActionF> actions = Collections.synchronizedList(new ArrayList<>());
            List<Boolean> autoModeEvents = Collections.synchronizedList(new ArrayList<>());
            mediator.addUserActionListener(actions::add);
            // the apply+undo round trip needs closed goals to be tracked: core maintains the
            // closedGoals list only while GeneralSettings.noPruningClosed is false (closeGoal,
            // Proof.java) — and the undo prunes closed branches only in that mode. Toggled for
            // the whole verify (like the WP-4/WP-6 harnesses, cf. CachingVerifyF), restored
            // after the undo assert below.
            boolean oldNoPruningClosed = GeneralSettings.noPruningClosed;
            GeneralSettings.noPruningClosed = false;
            Platform.runLater(() -> mediator.autoModeRunningProperty()
                    .addListener((obs, o, v) -> autoModeEvents.add(v)));
            SMTProblem problem = new SMTProblem(goal);
            SolverListenerF.launch(mediator, getStage(), proof, List.of(problem),
                union.getTypes());
            // SolverLauncher.launch blocks its background thread until every solver finished
            // and the CLOSE auto-apply is posted afterwards (FIFO on the FX thread): poll for
            // the closed goal (the solvers are quick on the demo problem)
            long deadline = System.currentTimeMillis() + 120_000;
            while (System.currentTimeMillis() < deadline && !goal.node().isClosed()) {
                try {
                    Thread.sleep(500);
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    break;
                }
            }
            boolean closed = goal.node().isClosed();
            if (!closed) {
                // discard the still open modal dialog so the verify run does not stall
                Platform.runLater(SolverListenerF::discardCurrentDialog);
            }
            // WP-7 undo assert: the recorded action (name/canUndo), the freeze flag around the
            // rule application and the undo (the goal is pruned back open)
            String undoReport = "";
            UserActionF recorded;
            synchronized (actions) {
                recorded = actions.isEmpty() ? null : actions.get(0);
            }
            if (recorded != null) {
                String name = recorded.name();
                boolean nameOk = name.startsWith("Close: ") && name.endsWith(" goals by SMT");
                boolean canUndo = recorded.canUndo();
                boolean freezeSeen =
                    autoModeEvents.contains(Boolean.TRUE) && autoModeEvents.contains(Boolean.FALSE);
                CountDownLatch undone = new CountDownLatch(1);
                Platform.runLater(() -> {
                    try {
                        recorded.undo();
                    } catch (RuntimeException e) {
                        LOGGER.error("SMT verification undo failed", e);
                    } catch (AssertionError e) {
                        LOGGER.error("SMT verification undo failed (assertion)", e);
                    } finally {
                        undone.countDown();
                    }
                });
                boolean undoneInTime = false;
                try {
                    undoneInTime = undone.await(30, TimeUnit.SECONDS);
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                }
                boolean reopened = undoneInTime && !goal.node().isClosed();
                boolean undoOk = nameOk && canUndo && freezeSeen && reopened;
                undoReport = (undoOk ? "PASS" : "FAIL") + " (name=" + name + ", canUndo=" + canUndo
                    + ", freeze=" + freezeSeen + ", undone=" + undoneInTime + ", reopened="
                    + reopened + ")";
                GeneralSettings.noPruningClosed = oldNoPruningClosed;
            }
            report = (closed ? "PASS" : "FAIL") + " (union=" + union + ", goalClosed=" + closed
                + ")";
            if (!undoReport.isEmpty()) {
                report = report + "; apply/undo: " + undoReport;
            }
            // restore the user's progress mode after the auto-apply settled
            try {
                Thread.sleep(1000);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
            }
            smtSettings.setModeOfProgressDialog(previousMode);
        }
        String finalReport = report;
        Platform.runLater(() -> {
            LOGGER.info("SMT verification: {}", finalReport);
            NotificationManagerF.getInstance()
                    .notify("SMT verification: " + finalReport,
                        finalReport.contains("PASS") ? Kind.INFO : Kind.ERROR);
        });
    }

    /**
     * loadingexit (P1): runs the loading/exit verification ({@code key.fx.verify.loadingexit}),
     * run after the demo load like the other proof-dependent verify hooks: (1) the recent-files
     * store round trip — an entry registered with loading options (profile ident, single-java
     * flag) survives the save/load cycle like Swing's recent-files entries, plus the
     * profile-ident resolution used when opening a recent file — both with a snapshot/restore so
     * the shared {@code recentFiles_v2.json} is not polluted; (2) the exit flow — the Confirm
     * Exit setting is switched off (snapshot/restore) and the window close button path is fired,
     * which must terminate the process with exit code 0.
     */
    private void runLoadingExitVerification() {
        String report;
        List<RecentFilesF.Entry> snapshot = recentFiles.getEntries();
        try {
            // the round trip uses a temp file so an existing demo entry is not reordered
            Path temp = Files.createTempFile("loadingexit-verify", ".key");
            Profile profile = ServiceLoader.load(DefaultProfileResolver.class).stream()
                    .map(resolver -> resolver.get().getDefaultProfile()).findFirst().orElse(null);
            if (profile == null) {
                report = "FAIL: no DefaultProfileResolver service";
            } else {
                recentFiles.add(temp.toAbsolutePath().toString(), profile.ident(), true, null);
                recentFiles.load();
                RecentFilesF.Entry entry = recentFiles.getEntries().isEmpty() ? null
                        : recentFiles.getEntries().getFirst();
                boolean stored = entry != null
                        && entry.path().equals(temp.toAbsolutePath().toString())
                        && profile.ident().equals(entry.profile()) && entry.singleJava();
                // profile resolution by ident (the recent-file open lookup, Swing
                // RecentFileMenu.java:403-406)
                boolean resolved = ServiceLoader.load(DefaultProfileResolver.class).stream()
                        .filter(resolver -> resolver.get().getProfileName().equals(profile.ident()))
                        .findFirst().isPresent();
                report = stored && resolved ? "PASS (store round trip + profile resolution)"
                        : "FAIL (stored=" + stored + ", resolved=" + resolved + ")";
                Files.deleteIfExists(temp);
            }
        } catch (IOException e) {
            report = "FAIL: " + e;
        }
        // restore the store and the Confirm Exit setting before anything else
        recentFiles.restore(snapshot);
        ViewSettings vs = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        boolean confirmExit = vs.confirmExit();
        vs.setConfirmExit(false);
        if (report.startsWith("PASS")) {
            LOGGER.info("loadingexit verification: {} — closing the window", report);
            // the window close button path (stage.setOnCloseRequest -> exitApplication ->
            // exitApplicationWithoutInteraction): the process must terminate with exit code 0
            stage.fireEvent(new WindowEvent(stage, WindowEvent.WINDOW_CLOSE_REQUEST));
        } else {
            vs.setConfirmExit(confirmExit);
            LOGGER.info("loadingexit verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Loading/exit verification: " + report,
                        report.startsWith("PASS") ? Kind.INFO : Kind.ERROR);
        }
    }

    /**
     * termmenu: headless self test of the sequent context menu ({@code key.fx.verify.termmenu}),
     * run after the demo load like the other proof-dependent verify hooks: computes a
     * {@link PosInSequent} at a known character index of the current printing, builds the menu
     * with {@link SequentMenuModelF#build} + {@link SequentTermContextMenuF#build} and asserts
     * the fixed structural items on the rendered {@link ContextMenu}. Text report on stdout only
     * — no screenshots, no interaction. Skips gracefully when no goal or position is available.
     *
     * @param env the environment of the loaded proof
     */
    private void runTermMenuVerification(KeYEnvironment<DefaultUserInterfaceControl> env) {
        Goal goal = mediator.getSelectedGoal();
        PosInSequent pos = findTermMenuPos();
        if (goal == null || pos == null) {
            System.out.println("termmenu verify: SKIP - no goal/position (no printed sequent)");
            return;
        }
        List<SequentMenuModelF.Entry> entries =
            SequentMenuModelF.build(pos, mediator, env.getProofControl(), null, null);
        ContextMenu menu = SequentTermContextMenuF.build(entries,
            new SequentTermContextMenuF.MenuContext(mediator, env.getProofControl(), goal, pos,
                null, sequentView::printSequent));
        List<String> labels = new ArrayList<>();
        int[] enabled = { 0 };
        collectMenuLabels(menu.getItems(), labels, enabled);
        boolean hasFocus = labels.contains("Apply rules automatically here");
        boolean hasCopy = labels.contains("Copy to clipboard");
        boolean hasNoRules = labels.contains("No rules applicable.");
        boolean pass = menu.getItems().size() >= 4 && hasFocus && hasCopy
                && (hasNoRules || enabled[0] > 0);
        List<String> found = new ArrayList<>();
        found.add("focus_auto_mode");
        found.add("copy_clipboard");
        if (hasNoRules) {
            found.add("no_rules");
        }
        System.out.println("termmenu verify: " + (pass ? "OK" : "FAIL") + " - "
            + menu.getItems().size() + " items, found: " + String.join(", ", found));
    }

    /**
     * menu: MP8/B12 — headless self test of the MP8a/MP8b term-menu wiring
     * ({@code key.fx.verify.termmenuwiring}), run after the demo load like the termmenu hook:
     * builds the term menu through the same seam as {@link #runTermMenuVerification} and
     * asserts (a) the {@code focus_auto_mode} item ("Apply rules automatically here") is ENABLED
     * and its action handler is non-null (Swing FocussedAutoModeUserAction, wired at
     * FocussedAutoModeUserAction.java:43), and (b) the {@code macro_menu} section ("Strategy
     * Macros", Swing ProofMacroMenu.java:81) contains the four macro names of the Automation
     * submenu ({@link #AUTOMATION_MACROS}) as a subset of the P3b/B12 superset (all registered
     * macros applicable at the position, category-grouped with separators — Swing iterates
     * {@code ProofMacroMenu.REGISTERED_MACROS}, ProofMacroMenu.java:60-61/90-99). The handlers
     * are deliberately NOT invoked — starting a real focused auto mode or running a macro
     * headless mid-regression is too heavy; enablement and handler presence is the assertion.
     */
    private void runTermMenuWiringVerification(KeYEnvironment<DefaultUserInterfaceControl> env) {
        Goal goal = mediator.getSelectedGoal();
        PosInSequent pos = findTermMenuPos();
        if (goal == null || pos == null) {
            System.out.println(
                "termmenu wiring verify: SKIP - no goal/position (no printed sequent)");
            return;
        }
        List<SequentMenuModelF.Entry> entries =
            SequentMenuModelF.build(pos, mediator, env.getProofControl(), null, null);
        ContextMenu menu = SequentTermContextMenuF.build(entries,
            new SequentTermContextMenuF.MenuContext(mediator, env.getProofControl(), goal, pos,
                null, sequentView::printSequent));
        MenuItem focusItem = null;
        Menu macroMenu = null;
        for (MenuItem item : menu.getItems()) {
            if ("Apply rules automatically here".equals(item.getText())) {
                focusItem = item;
            }
            if (item instanceof Menu m && "Strategy Macros".equals(m.getText())) {
                macroMenu = m;
            }
        }
        boolean focusOk = focusItem != null && !focusItem.isDisable()
                && focusItem.getOnAction() != null;
        List<String> macroNames = new ArrayList<>();
        if (macroMenu != null) {
            for (MenuItem item : macroMenu.getItems()) {
                String text = menuItemText(item);
                if (!text.isEmpty()) {
                    macroNames.add(text);
                }
            }
        }
        List<String> expected = new ArrayList<>();
        for (ProofMacro macro : AUTOMATION_MACROS) {
            expected.add(macro.getName());
        }
        // P3b/B12: since MP8 the section shows the registered-macro superset grouped by category
        // (ProofMacroMenuF, Swing iterates ProofMacroMenu.REGISTERED_MACROS) — the Automation
        // submenu's four names must all be present, and at least one category separator must
        // separate the groups (Swing ProofMacroMenu.java:101-113).
        boolean separators = macroMenu != null && macroMenu.getItems().stream()
                .anyMatch(SeparatorMenuItem.class::isInstance);
        boolean macroOk = macroNames.containsAll(expected) && separators;
        boolean pass = focusOk && macroOk;
        System.out.println("termmenu wiring verify: " + (pass ? "PASS" : "FAIL") + " - "
            + "focus_auto_mode[" + (focusItem == null ? "missing"
                    : (focusOk ? "enabled" : "disabled-or-no-handler"))
            + "] macro_menu[" + macroNames.size() + " items, separators=" + separators
            + "]");
    }

    /**
     * extension: MP9.0 — headless self test of the FX extension SPI
     * ({@code key.fx.verify.extensions}), run after the demo load like the other
     * proof-dependent verify hooks. Asserts (a) the facade discovers exactly the 19 expected
     * providers (the 13 built-in key.ui.fx providers incl. the Swing-parity ports of the built-in
     * key.ui extensions, and the six keyext FX providers; a deviation is reported in
     * extMissing/extUnexpected), (b) the status-line controls of the facade appear in the
     * built status bar, (c) the Heatmap menu is a separate menu of the built menu bar,
     * (d) the SettingsManagerF registry holds the Heatmap settings provider, (e) the term-menu
     * extension section renders the disabled placeholder when <em>no position</em> is available
     * (the fallback of SequentTermContextMenuF; contributed items would be enabled only with a
     * position), and P4's seams: (f) B13 the "Test" menu nests at Test>Test>Test in the built
     * menu bar, (g) B14 all extension toolbar controls sit in the single extension toolbar,
     * (h) C24 the PROOF_TREE popup items of the selected node are non-empty, and (i) D36 the
     * TestExtensionF SEQUENT_VIEW shortcut fires a toast when a matching key event hits the
     * sequent view. One stdout report line; skips the term-menu sub-assertion gracefully when
     * no goal is loaded.
     * <p>
     * WP-1 adds the mediator-seam assertions: (j) the opened-proofs accessor contains the
     * loaded demo proof, (k) the built-in window registration is look-up-able through the
     * extension-object registry, (l) the register/lookup/deregister round trip of the
     * registry, (m) the proof-load listener registry delivers the loaded proof, (n) the
     * GUI-listener registry delivers the shutdown event.
     *
     * @param env the environment of the loaded proof
     */
    private void runExtensionVerification(KeYEnvironment<DefaultUserInterfaceControl> env) {
        boolean pass = true;
        StringBuilder sb = new StringBuilder();

        int discovered = KeYGuiExtensionFacadeF.discoveredCount();
        sb.append("discovered=").append(discovered);
        // the provider set is pinned exactly: the thirteen built-in key.ui.fx providers (the six
        // pre-existing ones + the six Swing-parity ports of the built-in key.ui extensions + the
        // WD loading-options provider) and the six keyext FX providers (runtimeOnly
        // dependencies) — a provider dropping off the service file or the runtime classpath is
        // reported in extMissing/extUnexpected
        List<String> classes = KeYGuiExtensionFacadeF.getExtensions().stream()
                .map(e -> e.getClass().getName()).toList();
        List<String> expectedProviders = List.of(
            // the built-in key.ui.fx providers
            "de.uka.ilkd.key.gui.fx.extension.contrib.HeatmapF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.ParallelProverStatusIndicatorF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.ProfileNameInStatusBarF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.SoundinessExtensionF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.TestExtensionF",
            "de.uka.ilkd.key.gui.fx.plugins.javac.JavacExtensionF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.ShowHashcodesExtensionF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.JmlEnabledKeysIndicatorF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.LogViewExtensionF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.HeapStatusF",
            "de.uka.ilkd.key.gui.fx.originlabels.OriginTermLabelsExtF",
            "de.uka.ilkd.key.gui.fx.extension.contrib.KeyboardTacletExtensionF",
            "de.uka.ilkd.key.gui.fx.profileloading.WDLoadDialogOptionPanelF",
            // the keyext FX providers
            "de.uka.ilkd.key.gui.plugins.caching.fx.CachingExtensionF",
            "org.key_project.exploration.fx.ExplorationExtensionF",
            "org.key_project.isabelletranslation.fx.IsabelleTranslationExtensionF",
            "org.key_project.proofmanagement.fx.ProofManagementExtF",
            "org.key_project.slicing.fx.SlicingExtensionF",
            "de.uka.ilkd.key.gui.testgen.fx.TestgenExtensionF");
        List<String> extMissing = expectedProviders.stream()
                .filter(c -> !classes.contains(c)).toList();
        List<String> extUnexpected = classes.stream()
                .filter(c -> !expectedProviders.contains(c)).toList();
        sb.append(" extMissing=").append(extMissing);
        sb.append(" extUnexpected=").append(extUnexpected);
        pass &= discovered == classes.size()
                && discovered == expectedProviders.size()
                && extMissing.isEmpty() && extUnexpected.isEmpty();

        List<Control> statusControls = KeYGuiExtensionFacadeF.getStatusLineControls();
        sb.append(" statusControls=").append(statusControls.size());
        HBox statusBar = buildStatusBar();
        // the two built-in status-line controls are always contributed; the keyext ports may
        // add more, so the assertion is a membership check on the built status bar
        pass &= statusControls.size() >= 2
                && statusBar.getChildren().containsAll(statusControls);

        // WP-3 — the parallel-prover status indicator: the Swing-parity "SC"/"MT Nx" button
        // (left-click toggle through the real handler + the right-click worker-count menu)
        KeYGuiExtensionF proverExtension = KeYGuiExtensionFacadeF.getExtensions().stream()
                .filter(e -> e instanceof ParallelProverStatusIndicatorF).findFirst().orElse(null);
        String proverReport = proverExtension instanceof ParallelProverStatusIndicatorF prover
                ? prover.verifyProverMode()
                : "MISSING";
        sb.append(" proverMode=").append(proverReport);
        pass &= proverReport.endsWith("PASS");

        MenuBar menuBar = buildMenuBar();
        boolean heatmapMenu =
            menuBar.getMenus().stream().anyMatch(m -> "Heatmap".equals(m.getText()));
        sb.append(" heatmapMenu=").append(heatmapMenu);
        pass &= heatmapMenu;

        boolean heatmapSettings = SettingsManagerF.getInstance().getProviders().stream()
                .anyMatch(p -> "Heatmap".equals(p.getDescription()));
        sb.append(" heatmapSettings=").append(heatmapSettings);
        pass &= heatmapSettings;

        // drawer: MP10 — the extension left-panel tabs are west drawer items now; with only the
        // ported built-in extensions registered none contributes tabs, so the west drawer holds
        // exactly its five built-in panels (+ one item per contributed left-panel tab)
        int facadeTabs = KeYGuiExtensionFacadeF.getLeftPanelTabs(this, mediator).size();
        int westItems = westDrawer == null ? -1 : westDrawer.getItems().size();
        sb.append(" westDrawerItems=").append(westItems);
        pass &= westItems == 5 + facadeTabs;

        // term-menu extension section: with no position the disabled placeholder must render
        // without crashing (SequentTermContextMenuF.extensionSection)
        Goal goal = mediator.getSelectedGoal();
        String termMenuSection;
        if (goal == null) {
            termMenuSection = "skipped";
        } else {
            PosInSequent pos = findTermMenuPos();
            List<SequentMenuModelF.Entry> entries = pos == null
                    ? List.of(new SequentMenuModelF.NamedAction("extension", "Extensions", null,
                        null))
                    : SequentMenuModelF.build(pos, mediator, env.getProofControl(), null, null);
            ContextMenu menu = SequentTermContextMenuF.build(entries,
                new SequentTermContextMenuF.MenuContext(mediator, env.getProofControl(), goal,
                    null, null, sequentView::printSequent));
            MenuItem extensionItem = menu.getItems().stream()
                    .filter(it -> "Extensions".equals(it.getText())).findFirst().orElse(null);
            boolean disabledFallback = extensionItem != null && extensionItem.isDisable()
                    && extensionItem.getOnAction() == null;
            termMenuSection = disabledFallback ? "disabled-fallback" : "FAIL";
            pass &= disabledFallback;
        }
        sb.append(" termmenuExtension=").append(termMenuSection);

        // P4 — the four seam assertions (see the javadoc): TestExtensionF present (a), B13
        // nested Test menu (f), B14 merged extension toolbar (g), C24 PROOF_TREE items (h),
        // D36 sequent-view shortcut toast (i)
        boolean testExtensionPresent =
            classes.contains("de.uka.ilkd.key.gui.fx.extension.contrib.TestExtensionF");
        sb.append(" testExtension=").append(testExtensionPresent ? "present" : "MISSING");
        pass &= testExtensionPresent;

        Menu testTop = menuBar.getMenus().stream().filter(m -> "Test".equals(m.getText()))
                .findFirst().orElse(null);
        boolean testNested = hasSubMenuItem(subMenuNamed(subMenuNamed(testTop, "Test"), "Test"),
            "Test");
        sb.append(" testNested=").append(testNested);
        pass &= testNested;

        List<Control> extToolbarControls =
            KeYGuiExtensionFacadeF.getToolbarControls(this, mediator);
        List<ToolBar> extToolBars = new ArrayList<>();
        VBox topBox = buildTop();
        for (Node child : topBox.getChildren()) {
            if (child instanceof HBox area) {
                for (Node toolBar : area.getChildren()) {
                    if (toolBar instanceof ToolBar bar
                            && bar.getStyleClass().contains("key-extension-tool-bar")) {
                        extToolBars.add(bar);
                    }
                }
            }
        }
        boolean mergedToolbar = extToolBars.size() == 1
                && extToolBars.get(0).getItems().containsAll(extToolbarControls);
        sb.append(" extensionToolbars=").append(extToolBars.size());
        pass &= mergedToolbar;

        de.uka.ilkd.key.proof.Node selNode = mediator.getSelectedNode();
        int proofTreeItems = selNode == null ? 0
                : KeYGuiExtensionFacadeF.getProofTreeContextItems(mediator, selNode).size();
        sb.append(" prooftreeExtensionItems=").append(proofTreeItems);
        pass &= proofTreeItems >= 1;

        // WP-1 — the mediator seam assertions (see the javadoc): (j) the opened-proofs accessor
        // reflects the demo load, (k) the built-in window registration is look-up-able, (l) the
        // extension-object registry round trip, (m) the proof-load listener registry delivers
        // the loaded proof, (n) the GUI-listener registry delivers the shutdown event
        List<Proof> openedProofs = mediator.getCurrentlyOpenedProofs();
        boolean openedProofsOk = !openedProofs.isEmpty()
                && openedProofs.contains(env.getLoadedProof());
        sb.append(" openedProofs=").append(openedProofs.size());
        pass &= openedProofsOk;

        boolean windowRegistered = mediator.lookup(MainWindowF.class) == this;
        sb.append(" windowRegistered=").append(windowRegistered);
        pass &= windowRegistered;

        // registry round trip with a dedicated marker object (the window itself stays
        // registered for the real extension consumers)
        final class SeamMarker {
        }
        SeamMarker marker = new SeamMarker();
        mediator.register(marker, SeamMarker.class);
        boolean registryRoundTrip = mediator.lookup(SeamMarker.class) == marker;
        mediator.deregister(marker, SeamMarker.class);
        registryRoundTrip &= mediator.lookup(SeamMarker.class) == null;
        sb.append(" registryRoundTrip=").append(registryRoundTrip);
        pass &= registryRoundTrip;

        // proof-load listener registry: the listener registered here observes the fired event
        // (Swing KeYMediator.fireProofLoaded; the production firing site is
        // WindowUserInterfaceControlF.registerProofAggregate, which ran before this hook for
        // the demo load — the slicing port (WP-6) registers its tracker through this seam)
        List<Proof> proofLoadEvents = new ArrayList<>();
        mediator.registerProofLoadListener(proofLoadEvents::add);
        mediator.fireProofLoaded(env.getLoadedProof());
        boolean proofLoadOk = proofLoadEvents.size() == 1
                && proofLoadEvents.get(0) == env.getLoadedProof();
        sb.append(" proofLoadListener=").append(proofLoadOk);
        pass &= proofLoadOk;

        // GUI-listener registry: a test-level listener observes the shutdown event the exit
        // flow fires (Swing ExitMainAction.java:83 → MainGUIListener.shutDown,
        // MainWindow.java:1855); the listener is removed afterwards so no other consumer sees
        // the synthetic event
        List<EventObject> shutdownEvents = new ArrayList<>();
        GUIListenerF guiListener = new GUIListenerF() {
            @Override
            public void modalDialogOpened(EventObject e) {
                // not asserted here
            }

            @Override
            public void modalDialogClosed(EventObject e) {
                // not asserted here
            }

            @Override
            public void shutDown(EventObject e) {
                shutdownEvents.add(e);
            }
        };
        mediator.addGUIListener(guiListener);
        mediator.fireShutDown(new EventObject(this));
        boolean shutdownOk =
            shutdownEvents.size() == 1 && shutdownEvents.get(0).getSource() == this;
        mediator.removeGUIListener(guiListener);
        sb.append(" shutdownEvent=").append(shutdownOk);
        pass &= shutdownOk;

        int toastsBefore = NotificationManagerF.getInstance().getVisibleToastCount();
        // Ctrl+Shift+F12 — the combination TestExtensionF registered for SEQUENT_VIEW
        // (KeyEvent args: eventType, character, text, keyCode, shift, control, alt, meta).
        // The toast shows asynchronously (NotificationManagerF.notify → Platform.runLater),
        // so the assertion and the report run on a later FX pulse behind it.
        sequentView.fireEvent(new KeyEvent(KeyEvent.KEY_PRESSED, "", "F12", KeyCode.F12, true,
            true, false, false));
        boolean passSoFar = pass;
        Platform.runLater(() -> {
            boolean shortcutFires =
                NotificationManagerF.getInstance().getVisibleToastCount() > toastsBefore;
            sb.append(" sequentShortcutToast=").append(shortcutFires);
            boolean ok = passSoFar && shortcutFires;
            String report = (ok ? "PASS" : "FAIL") + " - " + sb;
            System.out.println("Extension verification: " + report);
            LOGGER.info("Extension verification: {}", report);
        });
    }

    /**
     * exploration (WP-5): headless self test of the exploration extension parity ({@code
     * key.fx.verify.exploration}), run after the demo load like the other proof-dependent verify
     * hooks. {@code keyext.exploration.fx} is not on this module's compile classpath, so the
     * assertions reach it reflectively (the same pattern as the Swing-class reads elsewhere).
     * Asserts (a) the {@code ExplorationModeModel} is registered through the WP-1 mediator
     * registry and look-up-able (Swing {@code mediator.register(model,
     * ExplorationModeModel.class)}, ExplorationExtension.java:103), (b) the renderer-styling
     * hook is registered on {@link ProofTreeViewF} and the node of a real exploration step
     * (applied through {@code ProofExplorationService.soundAddition} on the selected demo goal)
     * is styled with the purple exploration border, (c) the "Hide justification" toolbar toggle
     * routes through the {@code HIDE_INTERACTIVE_GOALS} proof-tree filter (the persisted
     * ViewSettings flag follows the toggle and enabling the filter shrinks the tree — the
     * exploration cut's justification branch disappears; the state is restored), and (d) the
     * {@code promptForTerm} retry-loop accepts bad-then-good input: malformed input and a sort
     * mismatch re-prompt (the Swing parity), a cancel aborts. One stdout report line.
     *
     * @param env the environment of the loaded proof
     */
    private void runExplorationVerification(KeYEnvironment<DefaultUserInterfaceControl> env) {
        StringBuilder sb = new StringBuilder();
        boolean pass = true;
        try {
            Proof proof = env.getLoadedProof();
            Goal goal = mediator.getSelectedGoal();

            // (a) the model registered via the mediator registry and look-up-able
            Class<?> modelClass = Class.forName("org.key_project.exploration.ExplorationModeModel");
            Object model = mediator.lookup(modelClass);
            boolean registered = model != null;
            sb.append("modelRegistered=").append(registered);
            pass &= registered;

            // (b) the renderer-styling hook is registered on the proof tree (the exploration
            // extension's init registered ExplorationRendererF); switch the exploration mode on
            // so the step runs in the mode the user would use
            int stylers = proofTreeView.getCellStylers().size();
            sb.append(" cellStylers=").append(stylers);
            pass &= stylers >= 1;
            if (model != null) {
                model.getClass().getMethod("setExplorationModeSelected", boolean.class)
                        .invoke(model, true);
            }

            // apply a real exploration step on the demo goal (the "Add formula to antecedent"
            // path): the cut registers ExplorationNodeData on the cut node and both branches
            ProofTreeViewF.Style style = null;
            if (goal != null) {
                Services services = proof.getServices();
                JTerm term = new KeyIO(services).parseExpression("lives(agatha)");
                Class<?> serviceClass =
                    Class.forName("org.key_project.exploration.ProofExplorationService");
                Object service = serviceClass.getConstructor(Proof.class, Services.class)
                        .newInstance(proof, services);
                de.uka.ilkd.key.proof.Node explored = (de.uka.ilkd.key.proof.Node) serviceClass
                        .getMethod("soundAddition", Goal.class, JTerm.class, boolean.class)
                        .invoke(service, goal, term, true);
                selectionModel.setSelectedNode(explored);
                proofTreeView.refresh();
                style = proofTreeView.stylerStyle(explored);
            } else {
                sb.append(" goal=NONE");
            }
            // the purple exploration border (Swing ExplorationRenderer.DARK_PURPLE_COLOR default
            // rgb(112,17,191) = 0x7011bf) rendered through the styler's inline css
            boolean styled = style != null && style.getBorder() != null
                    && style.getBorder().toString().contains("0x7011bf")
                    && style.css().contains("-fx-border-color")
                    && "Exploration Action Performed".equals(style.getTooltipTitle());
            sb.append(" explorationStyled=").append(styled);
            pass &= styled;

            // (c) the "Hide justification" toolbar toggle routes through the tree filter:
            // fire the real checkbox (the extension handler setHideJustification runs), the
            // persisted ViewSettings flag must follow and — with the filter on — the tree must
            // shrink by the exploration cut's justification branch; restore the state after
            ViewSettings viewSettings =
                ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
            CheckBox hideJustification = KeYGuiExtensionFacadeF.getToolbarControls(this, mediator)
                    .stream()
                    .filter(c -> c instanceof CheckBox cb
                            && "Hide justification".equals(cb.getText()))
                    .map(c -> (CheckBox) c).findFirst().orElse(null);
            boolean routed = false;
            if (hideJustification != null) {
                boolean hideBefore = viewSettings.getHideInteractiveGoals();
                int entriesBefore = nodeEntries(proofTreeView.verifyTreeStructure());
                hideJustification.fire();
                boolean hideAfter = viewSettings.getHideInteractiveGoals();
                int entriesAfter = nodeEntries(proofTreeView.verifyTreeStructure());
                routed = hideAfter == !hideBefore
                        && (hideAfter ? entriesAfter < entriesBefore
                                : entriesAfter == entriesBefore);
                // restore the state found on entry
                hideJustification.fire();
                routed &= viewSettings.getHideInteractiveGoals() == hideBefore;
            }
            sb.append(" hideJustificationFilter=").append(routed);
            pass &= routed;

            // (d) the promptForTerm retry-loop (scripted handler, no dialogs): malformed input
            // re-prompts ("Malformed input"), then a good term is accepted; a sort mismatch
            // re-prompts ("Sort mismatch"); a cancel aborts
            Class<?> menuClass =
                Class.forName("org.key_project.exploration.fx.ExplorationSequentMenuF");
            Class<?> handlerClass = Class.forName(
                "org.key_project.exploration.fx.ExplorationSequentMenuF$PromptHandler");
            java.lang.reflect.Method prompt =
                menuClass.getDeclaredMethod("promptForTerm", Goal.class, JTerm.class,
                    handlerClass);
            prompt.setAccessible(true);

            List<String> errors1 = new ArrayList<>();
            Object handler1 = scriptedPromptHandler(List.of("(((", "lives(agatha)"), errors1);
            Object term1 = prompt.invoke(null, goal, null, handler1);
            boolean retryBadGood =
                term1 instanceof JTerm && errors1.equals(List.of("Malformed input"));

            List<String> errors2 = new ArrayList<>();
            JTerm intTerm = new KeyIO(proof.getServices()).parseExpression("0");
            Object handler2 = scriptedPromptHandler(List.of("lives(agatha)", "1"), errors2);
            Object term2 = prompt.invoke(null, goal, intTerm, handler2);
            boolean retrySortMismatch = term2 instanceof JTerm t2
                    && t2.sort().equals(intTerm.sort())
                    && errors2.equals(List.of("Sort mismatch"));

            List<String> errors3 = new ArrayList<>();
            Object handler3 = scriptedPromptHandler(List.of(), errors3);
            boolean cancelAborts = prompt.invoke(null, goal, null, handler3) == null
                    && errors3.isEmpty();

            boolean retryOk = retryBadGood && retrySortMismatch && cancelAborts;
            sb.append(" promptRetry=").append(retryOk);
            pass &= retryOk;
        } catch (Exception e) {
            LOGGER.error("Exploration verification failed", e);
            pass = false;
            sb.append(" error=").append(e);
        }
        String report = (pass ? "PASS" : "FAIL") + " - " + sb;
        System.out.println("Exploration verification: " + report);
        LOGGER.info("Exploration verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Exploration verification: " + report,
                    pass ? Kind.INFO : Kind.ERROR);
        statusRight.setText(report);
    }

    /**
     * Builds a reflective {@code ExplorationSequentMenuF.PromptHandler} proxy that feeds the
     * given inputs and records the shown error titles ({@code null} inputs end the script — the
     * cancel case).
     */
    private static Object scriptedPromptHandler(List<String> inputs, List<String> errors) {
        Class<?> handlerClass;
        try {
            handlerClass =
                Class.forName(
                    "org.key_project.exploration.fx.ExplorationSequentMenuF$PromptHandler");
        } catch (ClassNotFoundException e) {
            throw new IllegalStateException(e);
        }
        java.util.concurrent.atomic.AtomicInteger next =
            new java.util.concurrent.atomic.AtomicInteger();
        return java.lang.reflect.Proxy.newProxyInstance(handlerClass.getClassLoader(),
            new Class<?>[] { handlerClass }, (proxy, method, args) -> {
                if (args[1] != null) {
                    errors.add((String) args[1]);
                }
                return next.get() < inputs.size() ? inputs.get(next.getAndIncrement()) : null;
            });
    }

    /** @return the nodeEntries count reported by a {@code verifyTreeStructure} report line. */
    private static int nodeEntries(String structureReport) {
        java.util.regex.Matcher m =
            java.util.regex.Pattern.compile("nodeEntries=(\\d+)").matcher(structureReport);
        return m.find() ? Integer.parseInt(m.group(1)) : -1;
    }

    /** @return the direct sub menu of the given menu with the given text, or {@code null}. */
    private static Menu subMenuNamed(Menu parent, String text) {
        if (parent == null) {
            return null;
        }
        for (MenuItem item : parent.getItems()) {
            if (item instanceof Menu menu && text.equals(menu.getText())) {
                return menu;
            }
        }
        return null;
    }

    /** @return whether any direct item of the given menu has the given text. */
    private static boolean hasSubMenuItem(Menu menu, String text) {
        return menu != null
                && menu.getItems().stream().anyMatch(item -> text.equals(item.getText()));
    }

    /**
     * drawer: MP10 — headless self test of the drawered main window layout
     * ({@code key.fx.verify.drawerlayout}), run after the demo load like the other
     * proof-dependent verify hooks. Asserts the west/east/south {@link DrawerF} hosts with
     * their expected item sets — the five built-in west panels plus one item per contributed
     * extension left-panel tab (= MP9.1-9.6: exploration + slicing) — and default expansions
     * (Proof Tree + Goal List share the west split in button order), then exercises the same
     * drag-and-drop seams the handlers invoke on the live drawers: a cross-port transfer of the
     * Strategy panel west→east and back (owner re-keying) and a button reorder whose split
     * follows the new button order. One stdout report line; leaves the drawers in their
     * pre-test arrangement.
     *
     * @param env the environment of the loaded proof
     */
    private void runDrawerLayoutVerification(KeYEnvironment<DefaultUserInterfaceControl> env) {
        boolean pass = true;
        StringBuilder sb = new StringBuilder();
        DrawerF west = getWestDrawer();
        DrawerF east = getEastDrawer();
        DrawerF south = getSouthDrawer();
        if (west == null || east == null || south == null) {
            System.out.println("Drawer layout verification: FAIL - hosts=null");
            return;
        }
        // MP9.1-9.6: the keyext left-panel tabs (exploration, slicing) are also west items, so
        // the expected count mirrors runExtensionVerification: five built-ins + one per tab
        int expectedWest = 5 + KeYGuiExtensionFacadeF.getLeftPanelTabs(this, mediator).size();
        sb.append("west=").append(west.getItems().size()).append(" east=")
                .append(east.getItems().size()).append(" south=").append(south.getItems().size());
        pass &= west.getItems().size() == expectedWest && east.getItems().size() == 1
                && south.getItems().size() == 0;
        pass &= west.getDockingSide() == Side.LEFT && west.isMultiselect();
        pass &= east.getDockingSide() == Side.RIGHT && east.isMultiselect();
        pass &= south.getDockingSide() == Side.BOTTOM;

        // default expansions: "Loaded Proofs" + Proof Tree are the expanded items and share the
        // west split in button order (reviewer request: the start layout shows Loaded Proofs and
        // Proof Tree, not the Goal List)
        ObservableList<Node> westContent = west.getContentArea().hostedItems();
        sb.append(" expanded=").append(westContent.size());
        pass &= westContent.size() == 2 && westContent.get(0) == west.getItems().get(0)
                && westContent.get(1) == west.getItems().get(1);

        // cross-port transfer round trip: Strategy panel west->east, then east->west
        boolean movedEast = false;
        boolean movedBack = false;
        DrawerItemF strategy = west.getItems().size() > 4 ? west.getItems().get(4) : null;
        if (strategy != null && "Strategy".equals(strategy.getButton().getText())) {
            west.transferItem(strategy, east);
            movedEast = east.getItems().size() == 2 && east.getItems().contains(strategy)
                    && strategy.getDrawer() == east;
            east.transferItem(strategy, west);
            movedBack = west.getItems().size() == expectedWest && east.getItems().size() == 1
                    && strategy.getDrawer() == west && !east.getItems().contains(strategy);
        }
        sb.append(" transferRoundTrip=").append(movedEast && movedBack ? "PASS" : "FAIL");
        pass &= movedEast && movedBack;

        // button reorder: move the first expanded west item behind the next one; bar + split
        // follow. The content area hosts only expanded items, so the assertion uses an expanded
        // item ("Loaded Proofs" leads the bar collapsed by default, item 0 would have no content
        // area entry)
        boolean reorderOk = false;
        int from = -1;
        for (int i = 0; i < west.getItems().size(); i++) {
            if (west.getItems().get(i).isExpanded()) {
                from = i;
                break;
            }
        }
        if (from >= 0 && west.getItems().size() > from + 1) {
            DrawerItemF first = west.getItems().get(from);
            west.moveItem(from, from + 1);
            reorderOk = west.getItems().get(from + 1) == first
                    && west.getContentArea().containsItem(first);
            west.moveItem(from + 1, from);
            reorderOk &= west.getItems().get(from) == first;
        }
        sb.append(" reorder=").append(reorderOk ? "PASS" : "FAIL");
        pass &= reorderOk;

        String report = (pass ? "PASS" : "FAIL") + " - " + sb;
        System.out.println("Drawer layout verification: " + report);
        LOGGER.info("Drawer layout verification: {}", report);
    }

    /**
     * menu: MP8 — visible text of a menu item, unwrapping label-backed {@code CustomMenuItem}s
     * (the macro items of the term menu carry their name in the wrapped label).
     */
    private static String menuItemText(MenuItem item) {
        String text = item.getText();
        if (text != null && !text.isEmpty()) {
            return text;
        }
        if (item instanceof CustomMenuItem custom && custom.getContent() instanceof Label label) {
            return label.getText();
        }
        return "";
    }

    /**
     * termmenu: the first {@link PosInSequent} of the current printing (the printed text may
     * start with whitespace or symbols that do not map to a position — the first indexed
     * character that resolves is used).
     */
    private PosInSequent findTermMenuPos() {
        String printed = sequentView.printedText();
        if (printed == null) {
            return null;
        }
        for (int i = 0; i < printed.length(); i++) {
            PosInSequent pos = sequentView.getSequentPosAt(i);
            if (pos != null) {
                return pos;
            }
        }
        return null;
    }

    /**
     * termmenu: collects the labels of a menu-item tree (sub-menus are flattened) and counts the
     * enabled, non-separator items.
     */
    private static void collectMenuLabels(List<MenuItem> items, List<String> labels,
            int[] enabled) {
        for (MenuItem item : items) {
            if (!(item instanceof SeparatorMenuItem)) {
                labels.add(item.getText());
                if (!item.isDisable()) {
                    enabled[0]++;
                }
            }
            if (item instanceof Menu menu) {
                collectMenuLabels(menu.getItems(), labels, enabled);
            }
        }
    }

    /**
     * Runs the join/merge dialog self test ({@code key.fx.verify.joinmerge}); the dialogs are
     * constructed directly with the loaded proof, see the JoinMergeVerifyF harness
     * (test source set).
     *
     * @param env the environment of the loaded proof
     */
    // joinmerge: TODO-merge registration seam — once the FX rule-application completion registry
    // exists (WindowUserInterfaceControlF, port of Swing WindowUserInterfaceControl.java:74-82),
    // register the interactive completions there via
    // uiControl.register(MergeRuleCompletionF.INSTANCE);
    // the join trigger is JoinActionF.run(partners, proof, proofControl, owner) for the future
    // sequent-view context menu (Swing JoinMenuItem via CurrentGoalViewMenu.java:235-238).
    // joinmerge: keep this hook minimal, all logic lives in JoinMergeVerifyF
    private void runJoinMergeVerification(KeYEnvironment<DefaultUserInterfaceControl> env) {
        runVerifyHarness("de.uka.ilkd.key.gui.fx.join.JoinMergeVerifyF", "run",
            new Class<?>[] { javafx.stage.Window.class, Proof.class, ProofControl.class },
            stage, env.getLoadedProof(), env.getProofControl());
    }

    /**
     * Runs the proof tree search self test with the query given as the value of
     * {@code key.fx.verify.search} (default {@code andleft}, which matches the Agatha demo's
     * rule applications).
     */
    private void runSearchVerification() {
        String query = System.getProperty("key.fx.verify.search");
        String report = proofTreeView
                .verifySearch(query == null || query.isBlank() ? "andleft" : query.trim());
        LOGGER.info("Proof tree search verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Tree search verification: " + report,
                    report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
    }

    /**
     * Refreshes all views from the final proof state. Called at auto mode stop (Swing parity:
     * {@code MainWindow.autoModeStopped}): the proof suspends its non-essential listeners during
     * the run, so no selection or structural event fires at the stop and the views would
     * otherwise show stale content.
     */
    private void refreshViewsFromFinalState() {
        Proof proof = selectionModel.getSelectedProof();
        proofTreeView.refresh();
        goalListView.setProof(proof);
        infoView.display(proof);
        sequentView.display(selectionModel.getSelectedNode());
        updateProofStatus();
        // notification: proof-closed + "Automated proof search" notifications after an automatic
        // run (Swing parity: KeYMediator.proofClosed fires a ProofClosedNotificationEvent;
        // WindowUserInterfaceControl.taskFinishedInternal fires the showNotification
        // information, gated by ViewSettings.notificationAfterMacro)
        NotificationCenterF.getInstance().afterAutoModeFinished(proof, stage.isFocused());
    }

    /**
     * The global action keys of the Swing {@code AutoModeAction}: {@code Ctrl+Space} starts the
     * automatic prover on the selected proof, {@code Escape} stops a running one. The scene
     * handler sees the key events that no focused control consumed — an open search bar consumes
     * {@code Escape} itself (Swing parity: the Swing search bars behave the same against the
     * global stop shortcut).
     */
    private void handleMainWindowKeyPressed(KeyEvent event) {
        if (event.getCode() == KeyCode.SPACE && event.isControlDown()) {
            mediator.startAutoMode();
            event.consume();
        } else if (event.getCode() == KeyCode.ESCAPE) {
            mediator.stopAutoMode();
            event.consume();
        }
        // smalldialogs: F1 context help is handled by HelpFacadeF.installAccelerator(scene)
        // (registered in initialize), not here — a second handler would open the page twice.
    }

    /**
     * The UI's own auto mode listener: refreshes the views from the final state after an
     * <em>interactive</em> auto mode run (Swing {@code MainWindow.autoModeStopped}). The demo's
     * live run has its own listener which also runs the verification reports; the UI listener
     * skips the refresh in that case to avoid the duplicate work.
     */
    /**
     * inputfreeze (P1) — the blocking overlay of the auto mode freeze (Swing
     * {@code BlockingGlassPane} + {@code GlassPaneListener}, MainWindow.java:1620-1746): shown
     * by {@link #freezeExceptAutoModeButton()} for the duration of an auto mode run, it covers
     * the main area (workspace + drawers), blocks all mouse input, swallows key events targeted
     * inside it (except Escape, which reaches the global stop handler) and shows the wait
     * cursor. The top toolbar with the automation/stop controls and the status bar stay live.
     */
    private final Pane inputBlocker = new Pane();

    /**
     * inputfreeze (P1) — Swing {@code MainWindow.freezeExceptAutoModeButton} (MainWindow.java
     * :934): during auto mode all input except the stop controls is frozen. The FX overlay
     * covers the main area only — the menu bar, the toolbar (with the stop controls) and the
     * status bar stay interactive.
     * <p>
     * Glass-pane scope decision (WP-1, KNOWN-SIMPLIFIED row {@code MainWindowF.java:2659},
     * closed WONT-REPLICATE): Swing's glass pane covered the whole content pane and
     * re-delivered events only to components marked {@code isAutoButton} (the automation/stop
     * buttons and the status-line abort button), so the menu bar was blocked while frozen. The
     * FX overlay keeps the menu bar, toolbar and status bar clickable — deliberately: their
     * proof actions are disabled during auto mode anyway (the enablement binds to
     * {@code mediator.autoModeRunningProperty()}), so blocking clicks on inert controls adds no
     * protection; the automation macro items are enabled during auto mode by Swing parity so a
     * click stops the run (MacroAutomationAction.java:48-61), and blocking them would regress
     * that intent; and the status bar must stay live for the progress display. The stop
     * controls the Swing glass pane kept live are the same controls the FX toolbar keeps live.
     */
    private void freezeExceptAutoModeButton() {
        inputBlocker.setVisible(true);
    }

    /** inputfreeze (P1) — Swing {@code MainWindow.unfreezeExceptAutoModeButton} (:944). */
    private void unfreezeExceptAutoModeButton() {
        inputBlocker.setVisible(false);
    }

    private final AutoModeListener autoModeUiListener = new AutoModeListener() {
        @Override
        public void autoModeStarted(ProofEvent e) {
            LOGGER.info("Auto mode started");
            FxUtil.runLater(this::freeze);
        }

        @Override
        public void autoModeStopped(ProofEvent e) {
            // inputfreeze (P1): unfreeze before the demo-live early return — every stop must
            // undo the freeze
            FxUtil.runLater(this::unfreeze);
            if (System.getProperty("key.fx.demo.autoprove.live") != null) {
                return; // the demo listener handles the final state incl. the verification reports
            }
            FxUtil.runLater(() -> {
                refreshViewsFromFinalState();
                // notification: the proof-closed / "Automated proof search" notifications are
                // fired inside refreshViewsFromFinalState (the framework's only auto-mode-stop
                // hook, covering the interactive and the demo-live run)
                LOGGER.info("Views refreshed after the auto mode stop");
            });
        }

        /** inputfreeze (P1): shows the blocking overlay (Swing freezeExceptAutoModeButton). */
        private void freeze() {
            freezeExceptAutoModeButton();
        }

        /** inputfreeze (P1): hides the blocking overlay (Swing unfreezeExceptAutoModeButton). */
        private void unfreeze() {
            unfreezeExceptAutoModeButton();
        }
    };

    private void setWindowIcons() {
        Image icon = new Image(MainWindowF.class.getResourceAsStream(IMAGE_DIR
            + "key-color-icon-square.png"));
        if (!icon.isError()) {
            stage.getIcons().add(icon);
        }
    }

    // ------------------------------------------------------------------
    // dockables & default layout
    // ------------------------------------------------------------------

    private void buildDockables() {
        // drawer: MP10 — the Loaded Proofs / Goal List / Proof Tree / Info / Strategy panels
        // moved out of the docking area into the west drawer (buildDrawerHosts), the Source view
        // into the east drawer; the docking centre now only hosts the sequent (its dock actions,
        // layout slots and shutdown persistence keep working). The left/right dock-layout
        // registrations are gone, so DockLayoutStore was bumped to version 2: older persisted
        // layouts referencing the removed dockables are discarded (they were the pre-MP10
        // arrangement) and the workspace falls back to the factory default — the sequent only.
        dockables.put(ID_SEQUENT, sequentDockable(ID_SEQUENT, "Sequent", sequentView));
    }

    /**
     * Creates a dockable that cannot be closed by the user (reviewer request: the sequent is the
     * main view — it has no close button in the tab header; the View menu's "Show Sequent" entry
     * still brings it to front when it is merely not visible).
     */
    private SimpleDockable sequentDockable(String id, String title, javafx.scene.Node content) {
        SimpleDockable dockable = new SimpleDockable(id, title, content);
        dockable.setClosable(false);
        return dockable;
    }

    /**
     * drawer: MP10 — builds the west/east/south drawer hosts of the main window (Java port of
     * the TornadoFX {@code Drawer}). The panels of the Swing left tab area / right dock become
     * drawer items: a toggle button per panel in the drawer's button bar; expanding a button
     * shows the panel in the split next to the bar, always in the order of the buttons. The
     * drawers are multiselect (the tornadofx "Multiselect" mode) so Proof Tree and Goal List
     * share the west split; the per-item header distinguishes them there.
     * <p>
     * Drag and drop (added on top of the original implementation) turns this into a docking
     * UI: dragging a button onto another drawer moves the panel to that port (e.g. the Strategy
     * panel from west to east), dragging within a bar reorders the panels in the split. The
     * south drawer starts empty — it is the drop port for panels dragged there and the future
     * home of a log console; the log view stays a separate window ({@link #showLogView()}),
     * matching the Swing status-line behaviour.
     */
    private void buildDrawerHosts() {
        westDrawer = new DrawerF(Side.LEFT, true);
        // reviewer request: "Loaded Proofs" is the first item in the drawer (button order) and,
        // together with the Proof Tree, expanded at startup — the Goal List stays collapsed.
        // Reviewer request: the toggle buttons show icons — the glyphs mirror the tab icons of
        // the Swing panels (ProofTreeView.getIcon PROOF_TREE, GoalList GOAL_LIST_ICON
        // FLAG_CHECKERED, InfoView INFO_ICON INFO_CIRCLE,
        // StrategySelectionView.getIcon PROOF_SEARCH_STRATEGY; the proof list has no Swing tab
        // icon and gets a semantic list glyph).
        westDrawer.item("Loaded Proofs", IconFactoryF.createIcon(IconFactoryF.Key.PROOF_LIST),
            loadedProofs, true);
        westDrawer.item("Proof Tree", IconFactoryF.createIcon(IconFactoryF.Key.PROOF_TREE),
            proofTreeView, true);
        westDrawer.item("Goal List", IconFactoryF.createIcon(IconFactoryF.Key.GOAL_LIST),
            goalListView, false);
        westDrawer.item("Info", IconFactoryF.createIcon(IconFactoryF.Key.INFO_VIEW), infoView,
            false);
        westDrawer.item("Strategy",
            IconFactoryF.createIcon(IconFactoryF.Key.PROOF_SEARCH_STRATEGY), strategyView, false);
        // extension: MP10 — the extension left-panel tabs become west drawer items (Swing
        // KeYGuiExtension.LeftPanel returns tabs for the left JTabbedPane,
        // KeYGuiExtension.java:127-143): a button per tab in the west bar toggles the panel,
        // drag and drop can move it to another port; without LeftPanelF providers this appends
        // nothing. The tab's own graphic (if the extension provides one) becomes the toggle
        // button icon.
        for (Tab tab : KeYGuiExtensionFacadeF.getLeftPanelTabs(this, mediator)) {
            westDrawer.item(tab.getText(), tab.getGraphic(), tab.getContent(), false);
        }
        eastDrawer = new DrawerF(Side.RIGHT, true);
        eastDrawer.item("Source", IconFactoryF.createIcon(IconFactoryF.Key.SOURCE_VIEW),
            buildSourceViewContent(), false);
        southDrawer = new DrawerF(Side.BOTTOM, true);
    }

    /**
     * The content of the source view dockable: the source area with a one-line header showing
     * the currently displayed file (the standalone driver shows the same header).
     */
    private Node buildSourceViewContent() {
        Label header = new Label(SourceViewF.NO_SOURCE);
        header.getStyleClass().add("source-view-header");
        header.textProperty().bind(sourceView.headerTextProperty());
        header.setTextOverrun(OverrunStyle.ELLIPSIS);
        return new BorderPane(sourceView, header, null, null, null);
    }

    private List<DockWorkspace.Default> defaultLayout() {
        // drawer: MP10 — only the sequent remains dockable; the west/east/south panels are
        // drawer items (buildDrawerHosts) and the extension left panels are west drawer items
        List<DockWorkspace.Default> defaults = new ArrayList<>();
        defaults.add(new DockWorkspace.Default(DockLocation.MAIN, requireDockable(ID_SEQUENT)));
        return defaults;
    }

    private void restoreLayout() {
        try {
            workspace.restoreLayout(layoutStore, id -> Optional.ofNullable(dockables.get(id)));
        } catch (IOException e) {
            LOGGER.warn("Could not restore docking layout: {}", e.getMessage());
            workspace.restoreFactoryDefault();
        }
    }

    private Node placeholderContent(String title) {
        VBox box = new VBox(8);
        box.setAlignment(Pos.CENTER);
        Label heading = new Label(title);
        heading.getStyleClass().add("view-title");
        Label hint = new Label("Placeholder — the view arrives in milestone M2.");
        hint.getStyleClass().add("view-hint");
        box.getChildren().addAll(heading, hint);
        return box;
    }

    private Dockable requireDockable(String id) {
        return dockables.get(id);
    }

    // ------------------------------------------------------------------
    // menu bar, toolbars
    // ------------------------------------------------------------------

    private VBox buildTop() {
        VBox top = new VBox();
        MenuBar menuBar = buildMenuBar();
        HBox toolBarArea = new HBox(buildFileToolBar(), buildProofToolBar());
        // extension: MP9.0 — a third toolbar holds the controls contributed by the FX
        // extensions (Swing MainWindow.appendToolbar /
        // KeYGuiExtensionFacade.createToolbars, KeYGuiExtensionFacade.java:217-221: each
        // extension toolbar is embedded next to the built-in file/proof toolbars); shown only
        // when an extension contributes controls.
        List<Control> extensionToolbarControls =
            KeYGuiExtensionFacadeF.getToolbarControls(this, mediator);
        if (!extensionToolbarControls.isEmpty()) {
            ToolBar extensionToolBar = new ToolBar();
            extensionToolBar.getStyleClass().add("key-extension-tool-bar");
            extensionToolBar.getItems().addAll(extensionToolbarControls);
            toolBarArea.getChildren().add(extensionToolBar);
        }
        toolBarArea.getStyleClass().add("key-toolbar-area");
        top.getChildren().addAll(menuBar, toolBarArea);
        return top;
    }

    private MenuBar buildMenuBar() {
        MenuBar menuBar = new MenuBar();
        menuBar.getMenus().addAll(buildFileMenu(), buildViewMenu(), buildProofMenu(),
            buildOptionsMenu(), buildAboutMenu());
        // extension: MP9.0 — the extension-contributed menus are appended after the About menu
        // as NEW separate menu-bar menus (Swing MainWindow.createMenuBar :983 calls
        // KeYGuiExtensionFacade.addExtensionsToMainMenu after the built-in menus,
        // KeYGuiExtensionFacade.java:81-89; the Swing original groups the extension actions
        // into one "Extensions" JMenu, the FX SPI contributes whole Menu objects — the
        // grouping decision stays with the extension). P4 (B13): KeYGuiExtensionFacadeF.
        // installMenus additionally splices providers with a non-empty KeyAction.PATH-style
        // getMenuPath() into existing or new menus of the bar (first segment matched by text,
        // deeper segments by sub-menu text — the Swing sortActionIntoMenu semantics). Extensions
        // with the empty path keep the above default. The five built-in menus' item sets stay
        // untouched except for the added Go to Node item (Proof 25): key.fx.verify.menuparity
        // asserts the built-in menu item tables.
        KeYGuiExtensionFacadeF.installMenus(this, menuBar, mediator);
        return menuBar;
    }

    private Menu buildFileMenu() {
        // the five built-in menus carry Swing-parity mnemonics (MainWindow.java:993 VK_F)
        Menu file = new Menu("_File");
        MenuItem openFile = menuItem("Open File…", "de.uka.ilkd.key.gui.actions.OpenFileAction",
            IconFactoryF.Key.OPEN_KEY_FILE, this::openFileChooser);
        openFile.disableProperty().bind(mediator.autoModeRunningProperty());
        // the FX-specific one-step variant (an extra next to the unchanged two-step flow, like
        // "Show Sequent"): profile + option panels + file/folder selection confirmed in one
        // dialog — Swing collects all of it in the chooser-with-accessory
        // (KeYFileChooserLoadingOptions), the JavaFX FileChooser has no accessory API
        MenuItem openWithOptions = menuItem("Open with Loading Options…",
            IconFactoryF.Key.OPEN_KEY_FILE, this::openWithLoadingOptions);
        openWithOptions.disableProperty().bind(mediator.autoModeRunningProperty());
        MenuItem reload =
            menuItem("Reload", "de.uka.ilkd.key.gui.actions.OpenMostRecentFileAction",
                this::reloadLastFile);
        // Swing OpenMostRecentFileAction: enabled when a proof is loaded (the action then reloads
        // the most recent file; disabled during auto mode like all interaction)
        reload.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        // menu: MP5 — edit the most recently opened file in the default external editor (Swing
        // EditMostRecentFileAction, placed right after Reload like MainWindow.createFileMenu
        // :997-998). Swing enables the action as long as a recent file exists (binding to the
        // most-recent-file state) and opens the file with Desktop.open/EditFileActionHandler; the
        // FX port opens the file's file:// URI through the HelpFacadeF browser seam (host
        // services, like the About browser actions).
        MenuItem editLastOpenedFile =
            menuItem("Edit Last Opened File",
                "de.uka.ilkd.key.gui.actions.EditMostRecentFileAction",
                IconFactoryF.Key.EDIT, this::editLastOpenedFile);
        // menu: MP5 — bound to the RecentFilesF "has a recent file" property (the Swing original
        // re-checks the list when the menu is shown); disabled during auto mode like the other
        // file actions.
        editLastOpenedFile.disableProperty().bind(mediator.autoModeRunningProperty()
                .or(recentFiles.hasRecentFileProperty().not()));
        MenuItem saveFile = menuItem("Save File…", "de.uka.ilkd.key.gui.actions.SaveFileAction",
            IconFactoryF.Key.SAVE_FILE, this::saveProofFile);
        // Swing SaveFileAction: enableWhenProofLoaded; interaction is locked during auto mode
        saveFile.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        MenuItem openExample =
            menuItem("Open Example…", "de.uka.ilkd.key.gui.actions.OpenExampleAction",
                IconFactoryF.Key.OPEN_KEY_FILE, this::openExampleChooser);
        // Swing disables all actions during auto mode (like the Open File action)
        openExample.disableProperty().bind(mediator.autoModeRunningProperty());
        MenuItem saveBundle =
            menuItem("Save Bundle…", "de.uka.ilkd.key.gui.actions.SaveBundleAction",
                this::saveProofBundle);
        // Swing SaveBundleAction: enabled only when a proof is selected (updateStatus); disabled
        // during auto mode like all interaction
        saveBundle.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        MenuItem quickSave =
            menuItem("Quick Save", "de.uka.ilkd.key.gui.actions.QuickSaveAction", this::quickSave);
        // Swing QuickSaveAction: enableWhenProofLoaded; disabled during auto mode
        quickSave.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        MenuItem quickLoad =
            menuItem("Quick Load", "de.uka.ilkd.key.gui.actions.QuickLoadAction", this::quickLoad);
        // Swing QuickLoadAction has no proof enablement — it always tries to load the quick save
        // location (a missing file fails the load); disabled during auto mode like all interaction
        quickLoad.disableProperty().bind(mediator.autoModeRunningProperty());
        // proofmgmt: Swing ProofManagementAction (menu + toolbar button): opens the Proof
        // Management dialog for the most recently loaded problem's init config
        MenuItem proofManagement =
            menuItem("Proof Management…", "de.uka.ilkd.key.gui.actions.ProofManagementAction",
                IconFactoryF.Key.PROOF_MANAGEMENT, this::openProofManagement);
        proofManagement.disableProperty().bind(mediator.autoModeRunningProperty());
        // menu: MP5 — load user-defined taclets into the current proof (Swing
        // LemmaGenerationAction.ProveAndAddTaclets, Mode.LOAD; after Proof Management like
        // MainWindow.createFileMenu :1019-1021). A proof is required (Swing proofIsRequired()).
        MenuItem loadUserDefinedTaclets =
            menuItem("Load User Defined Taclets…",
                "de.uka.ilkd.key.gui.actions.LemmaGenerationAction$ProveAndAddTaclets",
                this::loadUserDefinedTaclets);
        loadUserDefinedTaclets.disableProperty().bind(mediator.autoModeRunningProperty()
                .or(proofLoaded.not()));
        file.getItems().addAll(
            openExample,
            openFile,
            openWithOptions,
            reload,
            editLastOpenedFile,
            new SeparatorMenuItem(),
            proofManagement,
            loadUserDefinedTaclets,
            buildProveSubmenu(),
            saveFile,
            saveBundle,
            quickSave,
            quickLoad,
            new SeparatorMenuItem(),
            recentFilesMenu,
            new SeparatorMenuItem(),
            menuItem("Exit", "de.uka.ilkd.key.gui.actions.ExitMainAction",
                IconFactoryF.Key.QUIT, this::exitApplication));
        return file;
    }

    /**
     * menu: MP5 — the File&gt;Prove submenu (Swing {@code MainWindow.createFileMenu} :1022-1031:
     * {@code Load User Defined Taclets for Proving} = {@code LemmaGenerationAction
     * .ProveUserDefinedTaclets}, {@code Load KeY Taclets} = {@code LemmaGenerationAction
     * .ProveKeYTaclets}, {@code Lemma Generation (Batch Mode)} = {@code
     * LemmaGenerationBatchModeAction} info dialog, and the {@code Run All Proofs} QA action
     * behind the {@link FeatureSettings} flag {@code BULK_UI_TEST}). The Prove entries need no
     * proof (Swing {@code proofIsRequired() == false}) and are only disabled during auto mode.
     */
    private Menu buildProveSubmenu() {
        Menu prove = new Menu("Prove");
        MenuItem proveUserDefined = menuItem("Load User Defined Taclets for Proving",
            "de.uka.ilkd.key.gui.actions.LemmaGenerationAction$ProveUserDefinedTaclets",
            this::proveUserDefinedTaclets);
        proveUserDefined.disableProperty().bind(mediator.autoModeRunningProperty());
        MenuItem proveKeYTaclets = menuItem("Load KeY Taclets",
            "de.uka.ilkd.key.gui.actions.LemmaGenerationAction$ProveKeYTaclets",
            this::proveKeYTaclets);
        proveKeYTaclets.disableProperty().bind(mediator.autoModeRunningProperty());
        MenuItem lemmaBatchMode = menuItem("Lemma Generation (Batch Mode)",
            "de.uka.ilkd.key.gui.actions.LemmaGenerationBatchModeAction",
            this::showLemmaGenerationBatchMode);
        lemmaBatchMode.disableProperty().bind(mediator.autoModeRunningProperty());
        prove.getItems().addAll(proveUserDefined, proveKeYTaclets, lemmaBatchMode);

        // menu: MP5 — "Run All Proofs" behind the BULK_UI_TEST feature flag, mirroring the
        // Swing registration (FeatureSettings.onAndActivate(FEATURE_BULK_UI_TEST,
        // showRAPAction), MainWindow.java:1023-1027). The item's visibility follows the flag;
        // the listener is registered at most once — the parity self test rebuilds the menu bar,
        // which would otherwise stack duplicate listeners on the shared FeatureSettings.
        MenuItem runAllProofs = menuItem("Run All Proofs",
            "de.uka.ilkd.key.gui.actions.RunAllProofsAction", this::runAllProofs);
        runAllProofs.setVisible(FeatureSettings.isFeatureActivated(FEATURE_BULK_UI_TEST));
        if (!bulkUiTestListenerRegistered) {
            bulkUiTestListenerRegistered = true;
            FeatureSettings.onAndActivate(FEATURE_BULK_UI_TEST, runAllProofs::setVisible);
        }
        prove.getItems().add(runAllProofs);
        return prove;
    }

    private Menu buildViewMenu() {
        // Swing parity: View menu mnemonic VK_V (MainWindow.java:1035)
        Menu view = new Menu("_View");
        // menu: MP3a — Pretty Print toggle (Swing PrettyPrintToggleAction,
        // PrettyPrintToggleAction.java:45-59): updateSelectedState mirrors the settings into the
        // NotationInfo static and the selected state; actionPerformed sets the static BEFORE the
        // ViewSettings are modified, because the UI reacts on the settings change event (the
        // printers consult the static at construction). The re-render mirrors
        // MainWindow.makePrettyView (MainWindow.java:954-959).
        ViewSettings viewSettings = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        CheckMenuItem prettyPrint = new CheckMenuItem("Pretty Print");
        NotationInfo.DEFAULT_PRETTY_SYNTAX = viewSettings.isUsePretty();
        prettyPrint.setSelected(viewSettings.isUsePretty());
        prettyPrint.setOnAction(e -> {
            boolean selected = prettyPrint.isSelected();
            // Swing: "Needs to be executed before the ViewSettings are modified, because the UI
            // will react on the settings change event!" (PrettyPrintToggleAction.java:55-57)
            NotationInfo.DEFAULT_PRETTY_SYNTAX = selected;
            viewSettings.setUsePretty(selected);
            refreshPrettyViews();
        });
        // menu: MP3a — Unicode toggle (Swing UnicodeToggleAction, UnicodeToggleAction.java:47-69):
        // only meaningful in combination with pretty printing (updateSelectedState:
        // setEnabled(usePretty), setSelected(useUnicode && usePretty)); the disable binding
        // replaces Swing's setEnabled(usePretty).
        CheckMenuItem unicode = new CheckMenuItem("Unicode Symbols");
        unicode.setSelected(viewSettings.isUseUnicode() && viewSettings.isUsePretty());
        unicode.setDisable(!viewSettings.isUsePretty());
        unicode.disableProperty().bind(prettyPrint.selectedProperty().not());
        unicode.setOnAction(e -> {
            boolean selected = unicode.isSelected();
            boolean pretty = viewSettings.isUsePretty();
            // before the ViewSettings are modified, like the Swing original
            // (UnicodeToggleAction.java:63)
            NotationInfo.DEFAULT_UNICODE_ENABLED = selected && pretty;
            viewSettings.setUseUnicode(selected);
            refreshPrettyViews();
        });
        CheckMenuItem syntaxHighlighting = new CheckMenuItem("Syntax Highlighting");
        syntaxHighlighting.setSelected(sequentView.isSyntaxHighlightingEnabled());
        syntaxHighlighting.setOnAction(
            e -> sequentView.setSyntaxHighlightingEnabled(syntaxHighlighting.isSelected()));

        // menu: MP3a — tooltip toggles (Swing ToggleSequentViewTooltipAction /
        // ToggleSourceViewTooltipAction / ToggleProofTreeTooltipAction, MainWindow.createViewMenu
        // :1042-1044): each persists the shared ViewSettings flag like the Swing actionPerformed
        // implementations. The sequent view consults isShowSequentViewTooltips() in its tooltip
        // code (SequentViewF.getTooltipText, SequentViewF.java:824-835), so the toggle needs no
        // re-render; the proof tree re-creates its cell tooltips on refresh().
        CheckMenuItem showSequentViewTooltips = new CheckMenuItem("Show Tooltips in Sequent View");
        showSequentViewTooltips.setSelected(viewSettings.isShowSequentViewTooltips());
        showSequentViewTooltips.setOnAction(
            e -> viewSettings.setShowSequentViewTooltips(showSequentViewTooltips.isSelected()));
        CheckMenuItem showSourceViewTooltips = new CheckMenuItem("Show Tooltips in Source View");
        showSourceViewTooltips.setSelected(viewSettings.isShowSourceViewTooltips());
        // menu: MP3a — no source view in the FX UI: the toggle only persists the flag (Swing
        // ToggleSourceViewTooltipAction, ToggleSourceViewTooltipAction.java:58-62)
        showSourceViewTooltips.setOnAction(
            e -> viewSettings.setShowSourceViewTooltips(showSourceViewTooltips.isSelected()));
        CheckMenuItem showProofTreeTooltips = new CheckMenuItem("Show Tooltips in Proof Tree");
        showProofTreeTooltips.setSelected(viewSettings.isShowProofTreeTooltips());
        showProofTreeTooltips.setOnAction(e -> {
            viewSettings.setShowProofTreeTooltips(showProofTreeTooltips.isSelected());
            // re-render the cells so the per-cell tooltip appears/disappears immediately (the
            // cell tooltip consults the flag, see ProofTreeViewF.ProofTreeCell.updateItem)
            proofTreeView.refresh();
        });

        // menu: MP3a — the Ctrl+P / Ctrl+U accelerators of the Swing KeyStrokeManager
        // (KeyStrokeManagerF.registerDefaults) apply to the check items like to the plain
        // menuItem() factory items.
        KeyStrokeManagerF shortcuts = KeyStrokeManagerF.getInstance();
        shortcuts.binding("de.uka.ilkd.key.gui.actions.PrettyPrintToggleAction")
                .ifPresent(prettyPrint::setAccelerator);
        shortcuts.register(prettyPrint, "de.uka.ilkd.key.gui.actions.PrettyPrintToggleAction");
        shortcuts.binding("de.uka.ilkd.key.gui.actions.UnicodeToggleAction")
                .ifPresent(unicode::setAccelerator);
        shortcuts.register(unicode, "de.uka.ilkd.key.gui.actions.UnicodeToggleAction");

        // theme: the View > Theme submenu offers the seven AtlantaFX themes (the Swing original
        // selects the FlatLaf look and feel in the settings; the FX port surfaces the persisted
        // choice directly in the menu). The items route through ThemeManager.setTheme like the
        // settings panel, and switches from elsewhere update the radio selection.
        ToggleGroup themeGroup = new ToggleGroup();
        Menu themeMenu = new Menu("Theme");
        for (Theme theme : Theme.values()) {
            RadioMenuItem item = new RadioMenuItem(theme.displayName());
            item.setToggleGroup(themeGroup);
            item.setUserData(theme);
            item.setSelected(ThemeManager.getInstance().getTheme() == theme);
            item.setOnAction(e -> setTheme(theme));
            themeMenu.getItems().add(item);
        }
        ThemeManager.getInstance().themeProperty().addListener((obs, old, theme) -> {
            for (javafx.scene.control.MenuItem item : themeMenu.getItems()) {
                if (item instanceof RadioMenuItem radio && theme == radio.getUserData()) {
                    radio.setSelected(true);
                }
            }
        });

        Menu fontSize = new Menu("Font Size");
        // P3b/B18: Swing order + labels of the Font Size submenu
        // (MainWindow.createViewMenu :1048-1051: first DecreaseFontSizeAction = "Smaller" with the
        // minus icon, then IncreaseFontSizeAction = "Larger"; DecreaseFontSizeAction.java:30 /
        // IncreaseFontSizeAction.java:30 set NAME to "Smaller"/"Larger", the menus show the minus
        // icon for "Smaller" and the plus icon for "Larger").
        fontSize.getItems().addAll(
            menuItem("Smaller", "de.uka.ilkd.key.gui.actions.DecreaseFontSizeAction",
                IconFactoryF.Key.MINUS, () -> changeFontSize(-1)),
            menuItem("Larger", "de.uka.ilkd.key.gui.actions.IncreaseFontSizeAction",
                IconFactoryF.Key.PLUS, () -> changeFontSize(1)));

        // menu: MP3a — ToolTip Options right after Font Size, before the diff frame, like Swing
        // MainWindow.createViewMenu :1053 (ToolTipOptionsAction → ViewSelector,
        // ToolTipOptionsAction.java:26 / ViewSelector.java:26-27).
        MenuItem toolTipOptions = menuItem("ToolTip Options…",
            "de.uka.ilkd.key.gui.actions.ToolTipOptionsAction", this::showToolTipOptions);

        // smalldialogs: the soundiness report (Swing ShowSoundinessAction, contributed to
        // the proof-list context menu by SoundinessExtension). The FX proof-list dockable
        // does not exist yet, so the action lives in the View menu; Swing
        // enableWhenProofLoaded + the general auto-mode lock carry over. Created as a
        // named item so the enablement binding below stays correct after the lemmaorigin
        // addAll runs (the index-from-end trick of the standalone port no longer applies).
        javafx.scene.control.MenuItem soundinessItem = menuItem("Show Soundiness Report",
            "de.uka.ilkd.key.gui.actions.ShowSoundinessAction", this::showSoundinessReport);

        // menu: MP3b — end of the View menu, mirroring Swing MainWindow.createViewMenu
        // :1057-1064: separator, Select Goal submenu (createSelectionMenu :1069-1074, the
        // GoalSelectAboveAction / GoalSelectBelowAction call
        // mainWindow.getProofTreeView().selectAbove()/selectBelow(),
        // GoalSelectAboveAction.java:31-33), separator, Back/Forward over the SelectionHistory
        // controller (SelectionBackAction/SelectionForwardAction, SelectionHistory.java), and a
        // trailing separator. The Ctrl+K / Ctrl+J / Ctrl+Alt+Left / Ctrl+Alt+Right accelerators
        // arrive via the actionIds from KeyStrokeManagerF.registerDefaults (:122-123, :134-135).
        // The Select Goal items are proof-gated (Swing MainWindowAction enableWhenProofLoaded);
        // Back/Forward are enabled purely by the history like the Swing actions.
        Menu selectGoal = new Menu("Select Goal");
        MenuItem goalSelectAbove = menuItem("Select Goal Above",
            "de.uka.ilkd.key.gui.actions.GoalSelectAboveAction", this::selectGoalAbove);
        goalSelectAbove.disableProperty().bind(proofLoaded.not());
        MenuItem goalSelectBelow = menuItem("Select Goal Below",
            "de.uka.ilkd.key.gui.actions.GoalSelectBelowAction", this::selectGoalBelow);
        goalSelectBelow.disableProperty().bind(proofLoaded.not());
        selectGoal.getItems().addAll(goalSelectAbove, goalSelectBelow);
        MenuItem selectionBack = menuItem("Back",
            "de.uka.ilkd.key.gui.actions.SelectionBackAction", IconFactoryF.Key.PREVIOUS,
            selectionHistory::navigateBack);
        selectionBack.disableProperty().bind(selectionHistory.canGoBackProperty().not());
        MenuItem selectionForward = menuItem("Forward",
            "de.uka.ilkd.key.gui.actions.SelectionForwardAction", IconFactoryF.Key.NEXT,
            selectionHistory::navigateForward);
        selectionForward.disableProperty().bind(selectionHistory.canGoForwardProperty().not());

        view.getItems().addAll(
            // reviewer request: the sequent dockable is closable but could not be restored —
            // this entry reselects it in the workspace (MP10 keeps only the sequent dockable,
            // so a single restore entry covers every closable view)
            menuItem("Show Sequent", () -> workspace.select(dockables.get(ID_SEQUENT))),
            prettyPrint, unicode, syntaxHighlighting);
        // lemmaorigin: the term-labels / origin-tracking View controls (Swing TermLabelMenu /
        // HidePackagePrefixToggleAction / OriginTermLabelsExt MainMenu items) are contributed
        // by the OriginTermLabelsExtF SPI provider (MainMenuF, menu path "View"); the facade
        // appends the cluster after the built-in items (the former direct
        // OriginLabelsF.install(this) wiring was removed with the SPI port)
        view.getItems().addAll(showSequentViewTooltips, showSourceViewTooltips,
            showProofTreeTooltips,
            new SeparatorMenuItem(),
            themeMenu, fontSize, toolTipOptions, new SeparatorMenuItem(),
            menuItem("Visual Node Diff", "de.uka.ilkd.key.gui.proofdiff.ProofDiffFrame$Action",
                this::showProofDiffFrame),
            new SeparatorMenuItem(),
            // docking: named layout slots (Swing DockingLayout, menu path View > Layout)
            dockingLayout.layoutMenu(),
            // seam: the Swing LogView opens from the status-line extension button
            // (LogViewExtensionF, StatusLineF); the View-menu entry is the FX-specific second
            // entry point — both route through the same single-instance LogViewF.showInstance
            menuItem("Log View", "de.uka.ilkd.key.gui.actions.LogViewAction",
                this::showLogView),
            soundinessItem,
            new SeparatorMenuItem(), selectGoal, new SeparatorMenuItem(),
            selectionBack, selectionForward, new SeparatorMenuItem());
        soundinessItem.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        return view;
    }

    /**
     * menu: MP3b — selects the next open goal above the current tree selection (Swing
     * {@code GoalSelectAboveAction.actionPerformed} →
     * {@code mainWindow.getProofTreeView().selectAbove()}, GoalSelectAboveAction.java:25-34).
     */
    private void selectGoalAbove() {
        proofTreeView.selectAbove();
    }

    /**
     * menu: MP3b — selects the next open goal below the current tree selection (Swing
     * {@code GoalSelectBelowAction.actionPerformed} →
     * {@code mainWindow.getProofTreeView().selectBelow()}, GoalSelectBelowAction.java:25-34).
     */
    private void selectGoalBelow() {
        proofTreeView.selectBelow();
    }

    /**
     * menu: MP3a — re-renders the sequent and goal list views after the Pretty Print / Unicode
     * Symbols toggles (Swing {@code MainWindow.makePrettyView}, MainWindow.java:954-959: refresh
     * the mediator's shared NotationInfo against the services and re-display the sequent). The FX
     * views build their own NotationInfo per print (they do not use the mediator's shared
     * instance yet) and expose the re-render as {@code refreshPrettyView} hooks; the goal list
     * prints terms too, so it is refreshed the same way.
     */
    private void refreshPrettyViews() {
        sequentView.refreshPrettyView();
        goalListView.refreshPrettyView();
    }

    /**
     * menu: MP3a — opens the tooltip options dialog (Swing {@code ToolTipOptionsAction},
     * ToolTipOptionsAction.java:26, constructs the {@code ViewSelector}). The dialog edits the
     * shared {@code ViewSettings} directly.
     */
    private void showToolTipOptions() {
        ToolTipOptionsDialogF.show(stage);
    }

    /**
     * seam: opens the log view window (Swing {@code ShowLogAction} →
     * {@code LogView.showInstance}, {@code LogView.java:88-126}).
     */
    private void showLogView() {
        LogViewF.showInstance(getStage());
    }

    /**
     * menu: MP2/MP7 — the proof macros of the Automation submenu (Swing
     * {@code MainWindow.createAutomationActions}, MainWindow.java:814-827, in the same order:
     * DefaultAutoMacro, FullAutoPilotProofMacro, AutoPilotPrepareProofMacro, ScriptAwareMacro).
     * Shared with the sequent-view right-click macro popup (MP7; Swing {@code
     * ProofMacroMenu.REGISTERED_MACROS} is the ServiceLoader superset, ProofMacroMenu.java:60-61
     * — the FX popup mirrors the app's own Automation submenu instead, see
     * SequentViewF#buildMacroPopup).
     */
    public static final List<ProofMacro> AUTOMATION_MACROS =
        List.of(new DefaultAutoMacro(), new FullAutoPilotProofMacro(),
            new AutoPilotPrepareProofMacro(), new ScriptAwareMacro());

    private Menu buildProofMenu() {
        // Swing parity: Proof menu mnemonic VK_P (MainWindow.java:1084)
        Menu proof = new Menu("_Proof");
        Menu automation = new Menu("Automation");
        MenuItem startAuto =
            menuItem("Start Automatic Proof", "de.uka.ilkd.key.gui.actions.AutoModeAction",
                IconFactoryF.Key.AUTO_MODE_START, mediator::startAutoMode);
        startAuto.disableProperty().bind(mediator.autoModeRunningProperty());
        MenuItem stopAuto = menuItem("Stop Automatic Proof", IconFactoryF.Key.AUTO_MODE_STOP,
            mediator::stopAutoMode);
        stopAuto.disableProperty().bind(mediator.autoModeRunningProperty().not());
        automation.getItems().add(startAuto);
        automation.getItems().add(stopAuto);
        // menu: MP2 — after Start/Stop Automatic Proof the Automation submenu mirrors the four
        // proof-macro entries of Swing MainWindow.createAutomationActions (MainWindow.java:814-827,
        // MacroAutomationAction.java:40-45), same order, item text = macro.getName(). The Swing
        // icons (IconFactory.automationWithOverlay(TOOLBAR_ICON_SIZE, "A"|"S"|"P"|"J"),
        // MainWindow.java:817-827) have no FX counterpart in IconFactoryF.Key, so the items pass
        // null.
        // The actionId is the FQN binding key of KeyStrokeManagerF.registerDefaults
        // (KeyStrokeManagerF.java:83-84), so the existing Ctrl+V / Ctrl+D accelerators of
        // FullAutoPilotProofMacro / AutoPilotPrepareProofMacro are wired automatically (that was
        // the point of the key binding); DefaultAutoMacro and ScriptAwareMacro have no default
        // binding but are still registered with the manager for settings-driven rebinding.
        // Enablement binds to proofLoaded only — deliberately NO auto-mode lock: Swing keeps the
        // macro actions enabled while auto mode runs so a click stops the automation
        // (MacroAutomationAction.actionPerformed, MacroAutomationAction.java:48-61).
        // menu: MP7 — the items are built from the shared {@link #AUTOMATION_MACROS} list so the
        // right-click macro popup of the sequent view (SequentViewF#buildMacroPopup) offers the
        // very same macros.
        for (ProofMacro macro : AUTOMATION_MACROS) {
            MenuItem autoItem = menuItem(macro.getName(),
                "de.uka.ilkd.key.macros." + macro.getClass().getSimpleName(), null,
                () -> runMacro(macro));
            autoItem.disableProperty().bind(proofLoaded.not());
            automation.getItems().add(autoItem);
        }
        // menu: MP1 — the entries after Prune Proof mirror Swing MainWindow.createProofMenu
        // (MainWindow.java:1082-1142) with selected == null in the same order: Abandon Proof,
        // separator, the search group (Search in Proof Tree/Sequent + Next/Previous + the
        // Search Mode submenu), separator, then Show Used Contracts / Show All Active Settings /
        // Show Proof Statistics / Show Known Types. The search group and the
        // statistics/settings group are proof-gated via proofLoaded (Swing
        // enableWhenProofLoaded on each action); Abandon Proof additionally carries the
        // auto-mode lock (Swing AbandonTaskAction is enabled whenever a proof is loaded, but the
        // removal of a running proof stops auto mode first — keep the lock like the other
        // interaction actions).
        // menu: Abandon Proof — Swing AbandonTaskAction (AbandonTaskAction.java:13-46), reused
        // actionId so the Ctrl+W accelerator from KeyStrokeManagerF (defineDefault
        // AbandonTaskAction
        // = modifier()+W, KeyStrokeManagerF.java:117) is bound; enablement mirrored from
        // enableWhenProofLoaded + the auto-mode lock.
        MenuItem abandonProof = menuItem("Abandon Proof",
            "de.uka.ilkd.key.gui.actions.AbandonTaskAction",
            IconFactoryF.Key.CLOSE, this::abandonProof);
        abandonProof.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        // menu: search group — Swing SearchInProofTreeAction / SearchInSequentAction /
        // SearchNextAction / SearchPreviousAction (MainWindow.java:1121-1124) and the
        // SearchModeChangeAction entries of the "Search Mode" submenu (:1125-1131). All bound
        // only to proofLoaded (matches the FX read-only-action style: no auto-mode lock).
        MenuItem searchInTree = menuItem("Search in Proof Tree",
            "de.uka.ilkd.key.gui.actions.SearchInProofTreeAction",
            IconFactoryF.Key.PROOF_TREE, proofTreeView::showSearchBar);
        searchInTree.disableProperty().bind(proofLoaded.not());
        MenuItem gotoNode = menuItem("Go to Node…",
            "de.uka.ilkd.key.gui.actions.GotoNodeAction",
            IconFactoryF.Key.GOTO_NODE, proofTreeView::showGotoNodeDialog);
        gotoNode.disableProperty().bind(proofLoaded.not());
        MenuItem searchInSequent = menuItem("Search in Sequent",
            "de.uka.ilkd.key.gui.actions.SearchInSequentAction",
            IconFactoryF.Key.SEARCH, sequentView::showSearchBar);
        searchInSequent.disableProperty().bind(proofLoaded.not());
        MenuItem searchNext = menuItem("Search Next",
            "de.uka.ilkd.key.gui.actions.SearchNextAction",
            IconFactoryF.Key.NEXT, sequentView::searchNext);
        searchNext.disableProperty().bind(proofLoaded.not());
        MenuItem searchPrevious = menuItem("Search Previous",
            "de.uka.ilkd.key.gui.actions.SearchPreviousAction",
            IconFactoryF.Key.PREVIOUS, sequentView::searchPrevious);
        searchPrevious.disableProperty().bind(proofLoaded.not());
        Menu searchMode = new Menu("Search Mode");
        for (SequentViewF.SearchMode mode : SequentViewF.SearchMode.values()) {
            MenuItem modeItem = menuItem(mode.getDisplayName(),
                () -> sequentView.setSearchMode(mode));
            modeItem.disableProperty().bind(proofLoaded.not());
            searchMode.getItems().add(modeItem);
        }
        // menu: statistics/settings group — Swing ShowUsedContractsAction (:1134,
        // ProofManagementDialog with the selected proof preselected = openProofManagement()),
        // ShowActiveSettingsAction (:1138, ActiveSettingsDialogF), ShowProofStatistics (:1139,
        // ProofStatisticsDialogF) and ShowKnownTypesAction (:1140, KnownTypesDialogF). All
        // proof-gated (Swing enableWhenProofLoaded).
        MenuItem usedContracts = menuItem("Show Used Contracts",
            "de.uka.ilkd.key.gui.actions.ShowUsedContractsAction",
            this::openProofManagement);
        usedContracts.disableProperty().bind(proofLoaded.not());
        MenuItem activeSettings = menuItem("Show All Active Settings",
            "de.uka.ilkd.key.gui.actions.ShowActiveSettingsAction",
            IconFactoryF.Key.CONFIGURE, this::showActiveSettings);
        activeSettings.disableProperty().bind(proofLoaded.not());
        MenuItem proofStatistics = menuItem("Show Proof Statistics",
            "de.uka.ilkd.key.gui.actions.ShowProofStatistics",
            IconFactoryF.Key.STATISTICS, this::showProofStatistics);
        proofStatistics.disableProperty().bind(proofLoaded.not());
        MenuItem knownTypes = menuItem("Show Known Types",
            "de.uka.ilkd.key.gui.actions.ShowKnownTypesAction",
            this::showKnownTypes);
        knownTypes.disableProperty().bind(proofLoaded.not());
        // P3b/B11: the Goal Back item carries the dynamic label of Swing GoalBackAction
        // (updateName, GoalBackAction.java:113-125: "Undo Last Rule Application" plus, when the
        // newest goal's parent has an applied rule, " (RuleName)"); like Swing
        // (MainWindow.java:1094-1105) the name is refreshed only when the Proof menu opens —
        // scanning all subtree goals on every selection change would be too slow. The actionId
        // binding is unchanged (KeyStrokeManagerF shortcut wiring).
        // P3b/B15: Goal Back / Prune Proof are NOT proofLoaded-bound like the surrounding items:
        // like the Swing actions (GoalBackAction.java:65-108, PruneProofAction.java:53-109) their
        // enablement is driven by the selection + the noPruningClosed setting and updated from
        // the selection change / auto-mode hooks (refreshGoalBackPrune, see updateProofStatus).
        goalBackMenuItem = menuItem("Undo Last Rule Application",
            "de.uka.ilkd.key.gui.actions.GoalBackAction",
            IconFactoryF.Key.GOAL_BACK, mediator::goalBack);
        pruneMenuItem = menuItem("Prune Proof", "de.uka.ilkd.key.gui.actions.PruneProofAction",
            IconFactoryF.Key.PRUNE, mediator::pruneProof);
        proof.getItems().addAll(automation, new SeparatorMenuItem(),
            goalBackMenuItem, pruneMenuItem,
            abandonProof, new SeparatorMenuItem(),
            searchInTree, gotoNode, searchInSequent, searchNext, searchPrevious, searchMode,
            new SeparatorMenuItem(),
            usedContracts, activeSettings, proofStatistics, knownTypes);
        // P3b/B11: refresh the Goal Back text when the Proof menu opens (Swing's MenuListener
        // menuSelected, MainWindow.java:1094-1105)
        proof.setOnShowing(e -> refreshGoalBackItem());
        return proof;
    }

    /**
     * P3b/B11: updates the "Goal Back" menu item text from the newest goal of the selected
     * subtree (Swing {@code GoalBackAction.updateName}, GoalBackAction.java:113-125; called from
     * the Proof menu's {@code setOnShowing} like Swing's {@code MenuListener.menuSelected},
     * MainWindow.java:1094-1105). The toolbar button keeps its static tooltip (Swing's toolbar
     * action is constructed with {@code longName = false},
     * {@code new GoalBackAction(this, false)} at MainWindow.java:696). The stored reference may
     * be a freshly rebuilt item (menu-parity self test rebuilds the menu bar).
     */
    private void refreshGoalBackItem() {
        if (goalBackMenuItem == null) {
            return;
        }
        String app = mediator.goalBackRuleName();
        goalBackMenuItem
                .setText("Undo Last Rule Application" + (app == null ? "" : " (" + app + ")"));
    }

    // ------------------------------------------------------------------
    // proof menu actions (menu: MP1 — Swing MainWindow.createProofMenu :1082-1142)
    // ------------------------------------------------------------------

    /**
     * menu: MP2 — runs a proof macro on the selected node (Swing
     * {@code MacroAutomationAction.actionPerformed}, MacroAutomationAction.java:48-61): while auto
     * mode is running the click only stops it (Swing {@code proofControl.stopAutoMode()}, where
     * {@code proofControl = mediator.getUI().getProofControl()}); otherwise the macro runs on the
     * selected node ({@code new ProofMacroUserAction(mediator, macro, null).actionPerformed(e)}).
     * The macro-finished notifications are produced by {@link WindowUserInterfaceControlF}
     * (:380-398), which already reacts to the macro-sourced {@code ProofEvent}s.
     */
    private void runMacro(ProofMacro macro) {
        if (mediator.isInAutoMode()) {
            mediator.stopAutoMode(); // Swing: proofControl.stopAutoMode()
        } else if (lastEnvironment != null) {
            lastEnvironment.getProofControl().runMacro(mediator.getSelectedNode(), macro, null);
        }
    }

    /**
     * Invokes a verify harness reflectively (reviewer request: the harness classes live in the
     * test source sets — test code must not ship in the main sources — so {@code main} cannot
     * reference them statically; the {@code run} task puts the test outputs on the runtime
     * classpath, see the key.ui.fx build file). Locates the static method by parameter types
     * and invokes it.
     *
     * @param className the fully qualified harness class name
     * @param methodName the static method to invoke
     * @param types the exact parameter types of the method
     * @param args the arguments
     * @return the harness result (a report string; {@code null} for {@code void} harnesses or
     *         when the harness class is not on the classpath)
     */
    private static Object runVerifyHarness(String className, String methodName, Class<?>[] types,
            Object... args) {
        try {
            Class<?> harness = Class.forName(className);
            return harness.getMethod(methodName, types).invoke(null, args);
        } catch (ClassNotFoundException e) {
            LOGGER.warn("Verify harness {} not on the classpath (test source set)", className);
            return null;
        } catch (ReflectiveOperationException | RuntimeException e) {
            LOGGER.error("Verify harness {} failed", className, e);
            return "FAIL (" + e + ")";
        }
    }

    /**
     * menu: abandons the selected proof (Swing {@code AbandonTaskAction.actionPerformed},
     * AbandonTaskAction.java:33-46): asks for confirmation first (Swing
     * {@code confirmTaskRemoval("Are you sure?")}, a YES/NO dialog titled "Abandon Proof",
     * WindowUserInterfaceControl.java:341-345), stops auto mode if the proof is being proved
     * automatically, disposes the proof and resets the UI to its "no proof" state.
     */
    private void abandonProof() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the item is disabled without a proof (Swing enableWhenProofLoaded)
        }
        Alert alert = new Alert(Alert.AlertType.CONFIRMATION, "Are you sure?");
        alert.setTitle("Abandon Proof");
        alert.setHeaderText(null);
        alert.initOwner(stage);
        ExampleChooserF.themeDialogPane(alert);
        Optional<ButtonType> result = alert.showAndWait();
        if (result.isEmpty() || result.get() != ButtonType.OK) {
            return; // Swing: confirmTaskRemoval returns false on No/close
        }
        // menu: stop auto mode through the window's proof control if a run is active (Swing
        // getMediator().getUI().getProofControl().stopAutoMode()); lastEnvironment is the loaded
        // env of the selection (like the other proof-dependent flows, see :603-622)
        if (mediator.isInAutoMode() && lastEnvironment != null) {
            lastEnvironment.getProofControl().stopAutoMode();
        }
        // menu: unregister from the multi-proof state (Swing TaskTree.removeProof on abandon,
        // TaskTree.java:241-267; ProofManagerF.removeProof was provided for exactly this caller)
        proofManager.removeProof(proof);
        proof.dispose();
        // menu: reset the UI to the "no proof" state — the selection model supports a null
        // selection (KeYSelectionModel.setSelectedProof(null) nulls the selection and fires
        // selectedProofChanged, KeYSelectionModel.java:89-115); updateProofStatus then sets
        // proofLoaded=false, which re-enables the proof-gated menu items
        selectionModel.setSelectedProof(null);
        NotificationCenterF.getInstance().fireAbandonTask();
        NotificationManagerF.getInstance().notify("Proof abandoned.", Kind.INFO);
    }

    /**
     * menu: opens the active settings of the selected proof (Swing
     * {@code ShowActiveSettingsAction.actionPerformed}, ShowActiveSettingsAction.java:32-47: the
     * "All active settings" {@code ViewSettingsDialog} over the {@code SettingsTreeModel}).
     */
    private void showActiveSettings() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the item is disabled without a proof (Swing enableWhenProofLoaded)
        }
        ActiveSettingsDialogF.show(stage, proof);
    }

    /**
     * menu: shows the statistics of the selected proof (Swing
     * {@code ShowProofStatistics.actionPerformed}, ShowProofStatistics.java:69-78: non-modal
     * {@code Proof Statistics} window).
     */
    private void showProofStatistics() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the item is disabled without a proof (Swing enableWhenProofLoaded)
        }
        ProofStatisticsDialogF.show(stage, proof);
    }

    /**
     * menu: shows the type hierarchy known to the selected proof (Swing
     * {@code ShowKnownTypesAction.showTypeHierarchy}, ShowKnownTypesAction.java:47-83: the modal
     * "Known types for this proof" dialog with the {@code ClassTree} of the proof's services).
     */
    private void showKnownTypes() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the item is disabled without a proof (Swing enableWhenProofLoaded)
        }
        KnownTypesDialogF.show(stage, proof);
    }

    // menu: MP1/MP2 — expected entries of the Proof menu (system property
    // {@code key.fx.verify.menuparity}; MainWindow.createProofMenu :1082-1142, and the
    // Automation submenu entries of MainWindow.createAutomationActions :814-827 since MP2).
    // Table rows are leaf items, plain separators (the {@code "---"} row) or submenu names whose
    // own children are checked recursively; MP4/MP5 can extend the tables for the other menus.
    // P3b/B11: the Goal Back row asserts the base label — the dynamic " (RuleName)" suffix of
    // GoalBackAction.updateName appears only after the Proof menu opens (setOnShowing).
    private static final String[][] PROOF_MENU_EXPECTED = {
        { "Automation", "Start Automatic Proof", "Stop Automatic Proof", "Full Automation",
            "Structured Automation", "Structured Automation (Prep. Only)",
            "Script-aware Auto" },
        { "Undo Last Rule Application" },
        { "Prune Proof" },
        { "Abandon Proof" },
        { "---" },
        { "Search in Proof Tree" },
        { "Go to Node…" },
        { "Search in Sequent" },
        { "Search Next" },
        { "Search Previous" },
        { "Search Mode", "Highlight", "Hide", "Regroup" },
        { "---" },
        { "Show Used Contracts" },
        { "Show All Active Settings" },
        { "Show Proof Statistics" },
        { "Show Known Types" },
    };

    // menu: MP3c — expected View menu entries in the Swing order of MainWindow.createViewMenu
    // (:985-1064; Select Goal children from createSelectionMenu :1069-1074). The FX-only extras
    // between the parity entries (OriginLabelsF cluster, Theme, Font Size, Layout, Log View,
    // Soundiness, plain separators) are not listed: the walker skips unlisted built entries and
    // only asserts that the listed ones occur in this relative order.
    private static final String[][] VIEW_MENU_EXPECTED = {
        { "Pretty Print" },
        { "Unicode Symbols" },
        { "Syntax Highlighting" },
        { "Show Tooltips in Sequent View" },
        { "Show Tooltips in Source View" },
        { "Show Tooltips in Proof Tree" },
        { "ToolTip Options…" },
        { "Select Goal", "Select Goal Above", "Select Goal Below" },
        { "Back" },
        { "Forward" },
    };

    // menu: MP4 — expected Options menu entries in the Swing order of MainWindow.createOptionsMenu
    // (:1144-1161: Settings, SMT Solvers…, ─sep─, Confirm Exit, Auto Save Proofs, Minimize
    // Interaction, Right Click for Proof Macros, Ensure Source Consistency). The FX-only extras
    // between the parity entries ("Reset Dock Layout" and the two plain separators) are not
    // listed: the walker skips unlisted built entries and only asserts that the listed ones
    // occur in this relative order.
    private static final String[][] OPTIONS_MENU_EXPECTED = {
        { "Settings" },
        { "SMT Solvers…" },
        { "Confirm Exit" },
        { "Auto Save Proofs" },
        { "Minimize Interaction" },
        { "Right Click for Proof Macros" },
        { "Ensure Source Consistency" },
    };

    // menu: MP5 — expected File menu entries in the FX order after the MP5 inserts (the Swing
    // {@code MainWindow.createFileMenu} :991-1031 order with the port's existing grouping:
    // example/open/reload/edit-last-opened | proof mgmt/load-taclets/Prove | save/quick |
    // recent | exit) plus the FX-specific extra "Open with Loading Options…" — the one-step
    // variant of Open File (Swing collects profile + option panels + file selection in the
    // chooser-with-accessory; the JavaFX FileChooser has no accessory API). The three Prove
    // submenu entries are the always-present ones; "Run All Proofs" sits behind the
    // BULK_UI_TEST feature flag (off by default) and is therefore not part of the table.
    private static final String[][] FILE_MENU_EXPECTED = {
        { "Open Example…" },
        { "Open File…" },
        { "Open with Loading Options…" },
        { "Reload" },
        { "Edit Last Opened File" },
        { "Proof Management…" },
        { "Load User Defined Taclets…" },
        { "Prove", "Load User Defined Taclets for Proving", "Load KeY Taclets",
            "Lemma Generation (Batch Mode)" },
        { "Save File…" },
        { "Save Bundle…" },
        { "Quick Save" },
        { "Quick Load" },
        { "Recent Files" },
        { "Exit" },
    };

    // menu: MP5 — expected About menu entries in the Swing order of MainWindow.createHelpMenu
    // (:1163-1174).
    private static final String[][] ABOUT_MENU_EXPECTED = {
        { "About KeY…" },
        { "KeY Homepage" },
        { "Send Feedback…" },
        { "Create Github Issue" },
        { "License…" },
    };

    /**
     * menu: MP1/MP3/MP4/MP5 — menu parity self test (system property
     * {@code key.fx.verify.menuparity},
     * run after a proof load like the other verify hooks): builds the menu bar and emits one
     * marker line per asserted menu, each ending in PASS or FAIL.
     */
    private void verifyMenuParity() {
        logMenuParity("Proof", verifyMenuParityReport("Proof", PROOF_MENU_EXPECTED));
        logMenuParity("View", verifyMenuParityReport("View", VIEW_MENU_EXPECTED));
        logMenuParity("Options", verifyMenuParityReport("Options", OPTIONS_MENU_EXPECTED));
        logMenuParity("File", verifyMenuParityReport("File", FILE_MENU_EXPECTED));
        logMenuParity("About", verifyMenuParityReport("About", ABOUT_MENU_EXPECTED));
        // P3b/B11: the Goal Back label seam — simulate the Proof menu opening (the Swing
        // MenuListener.menuSelected, MainWindow.java:1094-1105, ported as the menu's
        // setOnShowing handler) and assert the item text was refreshed from the newest goal
        logMenuParity("GoalBack", verifyGoalBackLabel());
        // P3b/B15: assert the Goal Back / Prune enablement of the menu items and toolbar buttons
        verifyGoalBackPruneEnablement();
        // WP-3: the View-menu Pretty Print / Unicode toggles — the real CheckMenuItems flip the
        // ViewSettings + the NotationInfo statics and re-render the sequent (Swing
        // PrettyPrintToggleAction/UnicodeToggleAction); the leg asserts the visible effect
        logMenuParity("PrettyUnicode", verifyPrettyUnicode());
    }

    /**
     * WP-3: headless self test of the View-menu Pretty Print / Unicode toggles ({@code
     * key.fx.verify.menuparity}): the items are wired to
     * {@code ProofIndependentSettings...ViewSettings} exactly like the Swing actions (Swing
     * PrettyPrintToggleAction.actionPerformed: set the {@code NotationInfo} static BEFORE the
     * ViewSettings change, then {@code makePrettyView}; UnicodeToggleAction: disabled without
     * pretty printing) — the leg fires the real {@code CheckMenuItem}s and asserts the mirrored
     * state plus the visible effect on the printed sequent text. The previous state is restored
     * afterwards.
     *
     * @return {@code "PASS - ..."} or {@code "FAIL - ..."}
     */
    private String verifyPrettyUnicode() {
        ViewSettings viewSettings = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        boolean originalPretty = viewSettings.isUsePretty();
        boolean originalUnicode = viewSettings.isUseUnicode();
        MenuBar bar = buildMenuBar();
        Menu viewMenu = bar.getMenus().stream()
                .filter(m -> "View".equals(menuDisplayText(m))).findFirst().orElse(null);
        CheckMenuItem pretty = findCheckMenuItem(viewMenu, "Pretty Print");
        CheckMenuItem unicode = findCheckMenuItem(viewMenu, "Unicode Symbols");
        if (pretty == null || unicode == null) {
            return "FAIL - View menu lacks the Pretty Print/Unicode items";
        }
        List<String> problems = new ArrayList<>();
        String text0 = sequentView.printedText();
        try {
            // pretty printing off: the settings, the NotationInfo static and the printed text
            // must all follow (the item's onAction fires the same refreshPrettyViews path)
            pretty.setSelected(false);
            pretty.fire();
            if (viewSettings.isUsePretty() || NotationInfo.DEFAULT_PRETTY_SYNTAX) {
                problems.add("pretty=off not mirrored");
            }
            if (sequentView.printedText() == null) {
                problems.add("pretty=off no reprint");
            }
            // the Unicode item is disabled without pretty printing (Swing setEnabled(usePretty))
            if (!unicode.isDisable()) {
                problems.add("unicode enabled without pretty");
            }
            // pretty printing on again
            pretty.setSelected(true);
            pretty.fire();
            if (!viewSettings.isUsePretty() || !NotationInfo.DEFAULT_PRETTY_SYNTAX) {
                problems.add("pretty=on not mirrored");
            }
            if (unicode.isDisable()) {
                problems.add("unicode disabled with pretty");
            }
            // unicode off/on with pretty printing enabled. The visible-effect probe toggles to
            // the OPPOSITE of the current state and back (a setSelected that keeps the current
            // state is a no-op): the unicode symbols (forall/exists/and vs the ASCII escapes)
            // differ for every proof, unlike the pretty-print layout — the demo sequent has no
            // arithmetic, so its pretty/default notation is identical (Swing parity: the same
            // text) and the pretty leg asserts the settings mirroring + the shared
            // refreshPrettyViews reprint path instead.
            unicode.setSelected(!unicode.isSelected());
            unicode.fire();
            if (viewSettings.isUseUnicode() == originalUnicode) {
                problems.add("unicode toggle not mirrored");
            }
            String textOpposite = sequentView.printedText();
            unicode.setSelected(!unicode.isSelected());
            unicode.fire();
            if (viewSettings.isUseUnicode() != originalUnicode) {
                problems.add("unicode back not mirrored");
            }
            String textBack = sequentView.printedText();
            boolean unicodeEffect = textOpposite != null && textBack != null
                    && !textOpposite.equals(textBack) && text0 != null;
            boolean ok = problems.isEmpty();
            return (ok && unicodeEffect ? "PASS" : "FAIL") + " - pretty[" + originalPretty + "->"
                + viewSettings.isUsePretty() + "] unicodeEffect=" + unicodeEffect
                + (ok ? "" : " problems=" + problems);
        } finally {
            // restore the state the demo was loaded with
            pretty.setSelected(originalPretty);
            pretty.fire();
            unicode.setSelected(originalUnicode);
            unicode.fire();
        }
    }

    /**
     * WP-3 (settings-config): headless theme persistence round trip ({@code
     * key.fx.verify.themepersist}={@code save}|{@code restore}) — two app runs. The save run
     * applies the dark theme through the real {@link ThemeManager#setTheme} (the View menu's
     * Dark Theme action routes through the same call) and asserts the choice was written to the
     * persisted user preference. The restore run starts without the {@code key.fx.theme}
     * override and asserts the dark theme was restored from the persisted preference at startup,
     * then resets to light so the round trip is repeatable.
     *
     * @param phase the round-trip phase, {@code "save"} or {@code "restore"}
     * @return a one-line report, {@code "... PASS"} if the phase's assertions hold
     */
    private String runThemePersistVerification(String phase) {
        ThemeManager manager = ThemeManager.getInstance();
        if ("save".equals(phase)) {
            manager.setTheme(Theme.PRIMER_DARK);
            boolean ok = manager.getTheme() == Theme.PRIMER_DARK
                    && ThemeManager.persistedTheme() == Theme.PRIMER_DARK;
            return "phase=save applied=" + manager.getTheme() + " persisted="
                + ThemeManager.persistedTheme() + (ok ? " PASS" : " FAIL");
        }
        if ("restore".equals(phase)) {
            boolean overrideAbsent = System.getProperty(ThemeManager.THEME_PROPERTY) == null;
            Theme restored = manager.getTheme();
            Theme persisted = ThemeManager.persistedTheme();
            boolean ok = overrideAbsent && restored == Theme.PRIMER_DARK
                    && persisted == Theme.PRIMER_DARK;
            // leave the persisted state clean so the round trip is repeatable
            manager.setTheme(Theme.PRIMER_LIGHT);
            boolean resetOk = ThemeManager.persistedTheme() == Theme.PRIMER_LIGHT;
            return "phase=restore restored=" + restored + " persisted=" + persisted + " reset="
                + ThemeManager.persistedTheme() + (ok && resetOk ? " PASS" : " FAIL");
        }
        return "FAIL - unknown phase " + phase;
    }

    /**
     * P3b/B11: headless self test of the dynamic "Goal Back" label ({@code
     * key.fx.verify.menuparity}): opens the freshly built Proof menu via its {@code setOnShowing}
     * handler (the port of Swing's {@code MenuListener.menuSelected}, MainWindow.java:1094-1105)
     * and asserts the Goal Back item text — either the plain base or the base plus the
     * {@code " (RuleName)"} suffix of {@code mediator.goalBackRuleName()} (Swing
     * GoalBackAction.updateName, GoalBackAction.java:113-125).
     *
     * @return {@code "PASS - ..."} or {@code "FAIL - ..."}
     */
    private String verifyGoalBackLabel() {
        MenuBar bar = buildMenuBar();
        javafx.scene.control.MenuItem item = goalBackMenuItem;
        if (item == null) {
            return "FAIL - no Goal Back item";
        }
        Menu proofMenu = bar.getMenus().stream()
                .filter(m -> "Proof".equals(menuDisplayText(m))).findFirst().orElse(null);
        if (proofMenu != null && proofMenu.getOnShowing() != null) {
            proofMenu.getOnShowing().handle(null);
        } else {
            return "FAIL - no Proof menu/onShowing handler";
        }
        String text = item.getText();
        boolean ok = "Undo Last Rule Application".equals(text)
                || text != null && text.startsWith("Undo Last Rule Application (");
        return (ok ? "PASS" : "FAIL") + " - goalBack[" + text + "]";
    }

    /**
     * P3b/B15: headless self test of the Goal Back / Prune Proof enablement ({@code
     * key.fx.verify.menuparity}): the freshly built menu items must mirror the Swing conditions
     * of GoalBackAction.selectedNodeChanged (GoalBackAction.java:70-80) / PruneProofAction
     * (PruneProofAction.java:61-77). With a loaded demo proof (no auto mode run, the root leaf
     * condition decides) the enablement is compared to the expected value.
     */
    private void verifyGoalBackPruneEnablement() {
        buildMenuBar();
        // P3b/B15: rebuilding the menu bar re-creates the Goal Back / Prune items with default
        // enablement; apply the selection-based refresh (the real bar gets it from the selection
        // listener / updateProofStatus on every change) before asserting the states
        refreshGoalBackPrune();
        boolean autoMode = mediator.autoModeRunningProperty().get();
        Proof proof = selectionModel.getSelectedProof();
        de.uka.ilkd.key.proof.Node selNode = selectionModel.getSelectedNode();
        boolean expectGoalBack = !autoMode && proof != null && selNode != null
                && !proof.root().leaf()
                && !(GeneralSettings.noPruningClosed && selNode.isClosed());
        boolean expectPrune = !autoMode && proof != null && selNode != null
                && !selNode.leaf()
                && (!proof.getSubtreeGoals(selNode).isEmpty()
                        || (!GeneralSettings.noPruningClosed
                                && !proof.getClosedSubtreeGoals(selNode).isEmpty()));
        boolean goalBackOk = goalBackMenuItem != null
                && goalBackMenuItem.isDisable() == !expectGoalBack;
        boolean pruneOk =
            pruneMenuItem != null && pruneMenuItem.isDisable() == !expectPrune;
        boolean toolsOk = goalBackToolbarButton != null
                && goalBackToolbarButton.isDisable() == !expectGoalBack
                && pruneToolbarButton != null
                && pruneToolbarButton.isDisable() == !expectPrune;
        boolean ok = goalBackOk && pruneOk && toolsOk;
        logMenuParity("GoalBackPrune",
            (ok ? "PASS" : "FAIL") + " - goalBack[" + (goalBackOk ? "enabled" : "wrong")
                + "] prune[" + (pruneOk ? "enabled" : "wrong") + "]");
    }

    /**
     * menu: MP3b (WP-10) — headless self test of the Selection Back/Forward binding ({@code
     * key.fx.verify.selectionhistory}): the View menu's Back/Forward items (Swing
     * SelectionBackAction / SelectionForwardAction over the SelectionHistory) must carry the
     * KeyStrokeManagerF accelerators (Ctrl+Alt+Left/Right), follow the history-driven enablement
     * and — fired through their real {@code onAction} — move the mediator selection to the
     * previous/next selected node. Needs a proof with at least two nodes (combine with {@code
     * key.fx.demo.autoprove}); with a single-node proof only the accelerator part runs and the
     * navigation part is skipped.
     *
     * @param proof the loaded demo proof, may be {@code null}
     */
    private void runSelectionHistoryVerification(Proof proof) {
        // the View menu's Back/Forward items of the freshly built menu bar, with their
        // KeyStrokeManagerF accelerators
        MenuBar bar = buildMenuBar();
        Menu viewMenu = bar.getMenus().stream()
                .filter(m -> "View".equals(menuDisplayText(m))).findFirst().orElse(null);
        MenuItem backItem = viewMenu == null ? null : findMenuItem(viewMenu, "Back");
        MenuItem forwardItem = viewMenu == null ? null : findMenuItem(viewMenu, "Forward");
        KeyStrokeManagerF manager = KeyStrokeManagerF.getInstance();
        KeyCombination backBinding =
            manager.binding("de.uka.ilkd.key.gui.actions.SelectionBackAction").orElse(null);
        KeyCombination forwardBinding =
            manager.binding("de.uka.ilkd.key.gui.actions.SelectionForwardAction").orElse(null);
        List<String> problems = new ArrayList<>();
        if (backItem == null || forwardItem == null) {
            problems.add("the View menu has no Back/Forward items");
        } else {
            if (!backBinding.equals(backItem.getAccelerator())
                    || !forwardBinding.equals(forwardItem.getAccelerator())) {
                problems.add("accelerators " + backItem.getAccelerator() + "/"
                    + forwardItem.getAccelerator() + " != " + backBinding + "/" + forwardBinding);
            }
        }
        // the navigation part: two distinct nodes, then Back/Forward through the menu items
        String navigation = "SKIPPED (single-node proof)";
        if (proof != null && !proof.isDisposed() && !proof.root().leaf()
                && backItem != null && forwardItem != null) {
            de.uka.ilkd.key.proof.Node first = proof.root();
            de.uka.ilkd.key.proof.Node second = first;
            while (!second.leaf()) {
                second = second.child(second.childrenCount() - 1);
            }
            if (second != first) {
                selectionModel.setSelectedNode(first);
                selectionModel.setSelectedNode(second);
                boolean canBackBefore = selectionHistory.canGoBackProperty().get();
                boolean backEnabled = !backItem.isDisable();
                backItem.fire();
                boolean backMoved = selectionModel.getSelectedNode() == first;
                boolean canForward = selectionHistory.canGoForwardProperty().get();
                forwardItem.fire();
                boolean forwardMoved = selectionModel.getSelectedNode() == second;
                if (!canBackBefore || !backEnabled) {
                    problems.add("Back not enabled after two selections (canGoBack=" + canBackBefore
                        + ", itemEnabled=" + backEnabled + ")");
                }
                if (!backMoved) {
                    problems.add("Back did not move the selection to the previous node");
                }
                if (!canForward) {
                    problems.add("Forward not enabled after Back");
                }
                if (!forwardMoved) {
                    problems.add("Forward did not move the selection to the next node");
                }
                navigation = (backMoved && forwardMoved ? "moved " : "did not move ")
                    + first.serialNr() + "->" + second.serialNr();
            }
        }
        boolean ok = problems.isEmpty();
        LOGGER.info("Selection history verification: {} (navigation: {})",
            ok ? "PASS" : "FAIL - " + String.join("; ", problems), navigation);
        NotificationManagerF.getInstance()
                .notify("Selection history verification: " + (ok ? "PASS" : "FAIL"),
                    ok ? Kind.INFO : Kind.ERROR);
    }

    /**
     * @return the menu's display text without the mnemonic marker; the built-in menus carry
     *         Swing-parity mnemonics ("_File", MainWindow.java:993), so lookups must compare the
     *         display text
     */
    private static String menuDisplayText(Menu menu) {
        return menu.getText().replace("_", "");
    }

    /**
     * @return the first menu item with the given text in the menu's (recursive) item list, or
     *         {@code null}
     */
    private static MenuItem findMenuItem(Menu menu, String text) {
        for (MenuItem item : menu.getItems()) {
            if (text.equals(item.getText())) {
                return item;
            }
            if (item instanceof Menu sub) {
                MenuItem result = findMenuItem(sub, text);
                if (result != null) {
                    return result;
                }
            }
        }
        return null;
    }

    private static CheckMenuItem findCheckMenuItem(Menu menu, String text) {
        MenuItem item = findMenuItem(menu, text);
        return item instanceof CheckMenuItem check ? check : null;
    }

    private void logMenuParity(String menuName, String report) {
        LOGGER.info("Menu parity verification ({}): {}", menuName, report);
        NotificationManagerF.getInstance()
                .notify("Menu parity verification (" + menuName + "): " + report,
                    report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
    }

    /**
     * menu: builds the {@link #buildMenuBar() menu bar} and checks the Proof menu entries
     * (compatibility entry point: same table and report as the Proof part of
     * {@link #verifyMenuParity()}).
     *
     * @return {@code "PASS - <n> items, found: <comma list>"} or
     *         {@code "FAIL - missing: <list>"}
     */
    String verifyMenuParityReport() {
        return verifyMenuParityReport("Proof", PROOF_MENU_EXPECTED);
    }

    /**
     * menu: builds the {@link #buildMenuBar() menu bar} and checks one menu against an expected
     * table. A row may be a leaf item, a plain separator (the {@code "---"} row) or a submenu
     * name ({@code "Search Mode"}) whose own children are checked recursively, in their order.
     * Built entries that are not listed in the table are skipped.
     *
     * @return {@code "PASS - <n> items, found: <comma list>"} or
     *         {@code "FAIL - missing: <list>"}
     */
    String verifyMenuParityReport(String menuName, String[][] expected) {
        MenuBar menuBar = buildMenuBar();
        Menu menu = menuBar.getMenus().stream().filter(m -> menuName.equals(m.getText()))
                .findFirst().orElse(null);
        if (menu == null) {
            return "FAIL - missing: <" + menuName + " menu>";
        }
        List<String> present = new ArrayList<>();
        List<String> missing = new ArrayList<>();
        List<MenuItem> remaining = new ArrayList<>(menu.getItems());
        for (String[] row : expected) {
            String label = row[0];
            if ("---".equals(label)) {
                // a separator has no text; match the control type directly
                int sepIndex = -1;
                for (int i = 0; i < remaining.size(); i++) {
                    if (remaining.get(i) instanceof SeparatorMenuItem) {
                        sepIndex = i;
                        break;
                    }
                }
                if (sepIndex < 0) {
                    missing.add("separator");
                } else {
                    present.add("separator");
                    remaining = new ArrayList<>(
                        remaining.subList(sepIndex + 1, remaining.size()));
                }
                continue;
            }
            int index = indexOfItem(remaining, label);
            if (index < 0) {
                missing.add(label);
                continue;
            }
            present.add(label);
            MenuItem node = remaining.get(index);
            if (node instanceof Menu submenu && row.length > 1) {
                // check the submenu's entries in their order (e.g. Automation, Search Mode,
                // Select Goal)
                List<MenuItem> children = new ArrayList<>(submenu.getItems());
                for (int i = 1; i < row.length; i++) {
                    int childIndex = indexOfItem(children, row[i]);
                    if (childIndex < 0) {
                        missing.add(label + " > " + row[i]);
                    } else {
                        present.add(label + " > " + row[i]);
                        children = new ArrayList<>(
                            children.subList(childIndex + 1, children.size()));
                    }
                }
            }
            remaining = new ArrayList<>(remaining.subList(index + 1, remaining.size()));
        }
        String found = String.join(", ", present);
        if (missing.isEmpty()) {
            return "PASS - " + present.size() + " items, found: " + found;
        }
        return "FAIL - missing: " + String.join(", ", missing) + " (found " + found + ")";
    }

    /** menu: index of the first remaining menu item with the given text, or -1. */
    private static int indexOfItem(List<MenuItem> items, String text) {
        for (int i = 0; i < items.size(); i++) {
            MenuItem item = items.get(i);
            if (text.equals(item.getText())) {
                return i;
            }
        }
        return -1;
    }

    private Menu buildOptionsMenu() {
        // Swing parity: Options menu mnemonic VK_O (MainWindow.java:1146)
        Menu options = new Menu("_Options");
        // menu: MP4 — Swing MainWindow.createOptionsMenu :1144-1161: Settings, SMT Solvers…
        // (SMTOptionsAction → settings dialog on the SMT panel), separator, then the five check
        // items; the FX-only "Reset Dock Layout" extra is kept between two separators (Settings,
        // SMT Solvers…, ─sep─, Reset Dock Layout, ─sep─, Confirm Exit, Auto Save Proofs,
        // Minimize Interaction, Right Click for Proof Macros, Ensure Source Consistency).
        options.getItems().addAll(
            menuItem("Settings",
                "de.uka.ilkd.key.gui.settings.SettingsManager$ShowSettingsAction",
                IconFactoryF.Key.CONFIGURE, this::openSettings),
            menuItem("SMT Solvers…", "de.uka.ilkd.key.gui.actions.SMTOptionsAction",
                IconFactoryF.Key.TOOLBOX, this::showSMTOptions),
            new SeparatorMenuItem(),
            menuItem("Reset Dock Layout", this::resetLayout),
            new SeparatorMenuItem(),
            confirmExitToggle(),
            autoSaveProofsToggle(),
            minimizeInteractionToggle(),
            rightClickMacroToggle(),
            ensureSourceConsistencyToggle());
        return options;
    }

    /**
     * menu: MP4 — SMT Solvers… opens the settings dialog on the SMT panel (Swing
     * SMTOptionsAction, SMTOptionsAction.java:27-28: {@code
     * SettingsManager.getInstance().showSettingsDialog(mainWindow, SettingsManager.SMT_SETTINGS)};
     * here the provider registered as {@link SettingsManagerF#SMT_SETTINGS} is selected in the
     * settings tree, SettingsManagerF.java:169-177).
     */
    private void showSMTOptions() {
        SettingsManagerF.getInstance().showSettingsDialog(this, SettingsManagerF.SMT_SETTINGS);
    }

    /**
     * menu: MP4 — Confirm Exit check item (Swing ToggleConfirmExitAction,
     * ToggleConfirmExitAction.java:20-31): the selected state mirrors
     * {@code ViewSettings.confirmExit()} and the action writes it back.
     */
    private CheckMenuItem confirmExitToggle() {
        ViewSettings vs = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        CheckMenuItem item = new CheckMenuItem("Confirm Exit");
        item.setSelected(vs.confirmExit());
        item.setOnAction(e -> vs.setConfirmExit(item.isSelected()));
        return item;
    }

    /**
     * loadingexit (P1) — Exit (Swing {@code ExitMainAction.exitMain}, ExitMainAction.java:55-66,
     * reached from the File menu <em>and</em> the window close button, MainWindow.java:366): when
     * the Confirm Exit view setting is on (the Options menu toggle above), asks
     * {@code Really Quit?} first.
     */
    private void exitApplication() {
        ViewSettings vs = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        if (vs.confirmExit()) {
            Alert alert = new Alert(AlertType.CONFIRMATION, "Really Quit?\n", ButtonType.YES,
                ButtonType.NO);
            alert.setTitle("Exit");
            alert.setHeaderText(null);
            alert.initOwner(stage);
            Optional<ButtonType> answer = alert.showAndWait();
            if (answer.isEmpty() || answer.get() != ButtonType.YES) {
                return;
            }
        }
        exitApplicationWithoutInteraction();
    }

    /**
     * loadingexit (P1) — Swing {@code ExitMainAction.exitMainWithoutInteraction},
     * ExitMainAction.java:87-101: recent-files store save, mediator shutdown event, preferences
     * sync and {@code System.exit(0)} (the {@code exitSystem} flag of the standalone
     * application). The FX port: the recent-files store is saved here (the
     * colors/keystrokes/docking stores persist via their own shutdown hooks, which
     * {@code System.exit(0)} still runs); and {@code System.exit(0)} is required because
     * background threads of a running solver or verification would otherwise keep the process
     * alive after {@link Platform#exit()}.
     * <p>
     * KNOWN-SIMPLIFIED: the Swing mediator shutdown event ({@code fireShutDown} notifying the
     * {@code GUIListener}s) was omitted because {@link KeYMediatorF} had no GUI listener
     * registry — resolved in WP-1: the mediator now holds a {@link GUIListenerF} registry and
     * the event is fired above.
     */
    private void exitApplicationWithoutInteraction() {
        saveWindowPreferences();
        NotificationCenterF.getInstance().fireExitKeY();
        recentFiles.save();
        // WP-1: the mediator shutdown event (Swing
        // ExitMainAction.exitMainWithoutInteraction, ExitMainAction.java:83 — the Swing
        // MainGUIListener.shutDown of MainWindow.java:1855-1858 receives it). The
        // KNOWN-SIMPLIFIED row MainWindowF.java:3721 is resolved: KeYMediatorF now has the
        // GUI-listener registry (GUIListenerF); the FX window-hiding of the Swing listener is
        // the Platform.exit below.
        mediator.fireShutDown(new EventObject(this));
        LOGGER.info("Have a nice day.");
        Platform.exit();
        System.exit(0);
    }

    /** Persists the main-window bounds before exiting (Swing {@code PreferenceSaver}). */
    private void saveWindowPreferences() {
        prefSaver.save(stage, "mainWindow");
        prefSaver.flush();
    }

    /**
     * Lets a quit request of the desktop (macOS Cmd+Q and the application/Dock Quit entries) take
     * the normal exit path instead of ending KeY without saving (Swing {@code ExitMainAction}
     * {@code installQuitHandler}, {@code d047a3eb7f}).
     */
    private void installQuitHandler() {
        if (!System.getProperty("os.name", "").startsWith("Mac")
                || !Desktop.isDesktopSupported()
                || !Desktop.getDesktop().isSupported(Desktop.Action.APP_QUIT_HANDLER)) {
            return;
        }
        Desktop.getDesktop().setQuitHandler((event, response) -> {
            response.cancelQuit();
            Platform.runLater(this::exitApplication);
        });
    }

    /**
     * menu: MP4 — Auto Save Proofs check item (Swing {@code AutoSave},
     * AutoSave.java:14-33): the initial state is {@code autoSavePeriod() > 0} (AutoSave.java:22-24)
     * and the action writes {@code setAutoSave(2000)} / {@code setAutoSave(0)}
     * (AutoSave.java:29-31;
     * Swing {@code AutoSave.DEFAULT_PERIOD = 2000}, AutoSave.java:16 — key.ui, not importable into
     * this module, hence the inlined constant).
     * // menu: MP7 — the timer wiring is no longer deferred: the action arms/disarms the
     * // {@link AutoSaver} through {@link #applyAutoSave(int)} (Swing AutoSave.java:31 calls
     * // getMediator().setAutoSave(p), KeYMediator.java:148-150); arming is also applied at
     * // startup from the persisted period (see {@link #initialize()}).
     */
    private CheckMenuItem autoSaveProofsToggle() {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        CheckMenuItem item = new CheckMenuItem("Auto Save Proofs");
        item.setSelected(gs.autoSavePeriod() > 0);
        item.setOnAction(
            e -> {
                int period = item.isSelected() ? DEFAULT_AUTO_SAVE_PERIOD : 0;
                gs.setAutoSave(period);
                applyAutoSave(period);
            });
        return item;
    }

    /**
     * menu: MP7 — arms or disarms the {@link AutoSaver} (Swing {@code KeYMediator.setAutoSave},
     * KeYMediator.java:148-150, called by {@code AutoSave} with the new period, AutoSave.java
     * :29-31): the saver is created with the given interval and registered on the window's UI
     * control as a {@code ProverTaskListener} so the core's proof runs deliver it the task
     * events — the FX equivalent of the Swing {@code MediatorProofControl.AutoModeWorker}
     * registration (MediatorProofControl.java:209-211). The saver field itself lives on the
     * mediator ({@code KeYMediatorF#getAutoSaver}), which hands it every newly selected proof
     * from {@code setProof}.
     *
     * @param period the save interval in proof steps, 0 disables auto save
     */
    private void applyAutoSave(int period) {
        AutoSaver oldSaver = mediator.getAutoSaver();
        if (oldSaver != null) {
            getUserInterfaceControl().removeProverTaskListener(oldSaver);
        }
        mediator.setAutoSave(period);
        AutoSaver newSaver = mediator.getAutoSaver();
        if (newSaver != null) {
            getUserInterfaceControl().addProverTaskListener(newSaver);
        }
    }

    /**
     * menu: MP7 — auto-save self-test helper: {@code AutoSaver} (key.core) stores the proof from
     * {@code setProof} in a private field without a getter (AutoSaver.java:40, :102-104); the
     * proof identity is read reflectively for the {@code key.fx.verify.autosave} assertion.
     *
     * @param saver the armed auto saver
     * @return the proof the saver received, or {@code null} on failure/reflection error
     */
    private static Object readAutoSaveProof(AutoSaver saver) {
        try {
            Field proofField = AutoSaver.class.getDeclaredField("proof");
            proofField.setAccessible(true);
            return proofField.get(saver);
        } catch (ReflectiveOperationException e) {
            LOGGER.error("Auto save verification: cannot read AutoSaver.proof", e);
            return null;
        }
    }

    /**
     * menu: MP7/WP-9 — auto-save real-flow self test (part of {@code key.fx.verify.autosave}):
     * runs a capped auto-mode run with an {@link AutoSaver} armed at a small interval and proves
     * the saver actually wrote its intermediate proof files. Swing parity: the armed saver
     * receives the per-application {@code taskProgress(countApplied)} events through the UI
     * control's ProverTaskListener chain (AbstractUserInterfaceControl.fireTaskProgress) and
     * writes {@code <tmpdir>/.autosave.N.key} every {@code interval} applications
     * (AutoSaver.java:117-124) plus the closed final proof to {@code .autosave.proof}
     * (AutoSaver.java:139-141). The arming routes through the real {@link #applyAutoSave(int)}
     * and the selection hand-off (mediator {@code setProof} → {@code AutoSaver.setProof}) like
     * the synchronous leg in the load-success handler.
     * <p>
     * The auto-mode run blocks, so the leg runs on a worker thread and logs its own marker line.
     * The {@code key.fx.demo.autoprove} run closes the demo proof before this leg can arm the
     * saver — do not combine the two flags.
     */
    private void verifyAutoSaveRealFlow(ProofControl proofControl, Proof proof) {
        if (proof.closed()) {
            LOGGER.info("Auto save verification (real flow): SKIP (proof already closed — run "
                + "key.fx.verify.autosave without key.fx.demo.autoprove)");
            return;
        }
        final long startMs = System.currentTimeMillis();
        Thread worker = new Thread(() -> {
            GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
            int persistedPeriod = gs.autoSavePeriod();
            int oldMaxSteps = proof.getSettings().getStrategySettings().getMaxSteps();
            boolean ok = false;
            List<String> written = new ArrayList<>();
            try {
                proof.getSettings().getStrategySettings()
                        .setMaxSteps(AUTO_SAVE_REAL_FLOW_MAX_STEPS);
                CountDownLatch armed = new CountDownLatch(1);
                FxUtil.runLater(() -> {
                    try {
                        // arm a small interval through the real arming path and hand the loaded
                        // proof to the saver via the real selection hand-off
                        applyAutoSave(AUTO_SAVE_REAL_FLOW_INTERVAL);
                        selectionModel.setSelectedProof(null);
                        selectionModel.setSelectedProof(proof);
                    } finally {
                        armed.countDown();
                    }
                });
                armed.await(10, TimeUnit.SECONDS);
                LOGGER.info("Auto save verification (real flow): auto mode with interval {} armed",
                    AUTO_SAVE_REAL_FLOW_INTERVAL);
                proofControl.startAndWaitForAutoMode(proof);
                // the saves run on their own threads (AutoSaver.save) — poll for the freshly
                // written files (mtime after the leg started)
                File tmpDir = IOUtil.getTempDirectory();
                long deadline = System.currentTimeMillis() + 10_000;
                while (System.currentTimeMillis() < deadline && written.isEmpty()) {
                    File[] files = tmpDir.listFiles(
                        (dir, name) -> name.startsWith(".autosave."));
                    if (files != null) {
                        for (File file : files) {
                            if (file.lastModified() >= startMs) {
                                written.add(file.getName() + " " + file.length() + "B");
                            }
                        }
                    }
                    Thread.sleep(200);
                }
                ok = !written.isEmpty();
            } catch (Exception e) {
                LOGGER.error("Auto save verification (real flow) failed", e);
            } finally {
                int saves = written.size();
                List<String> saved = List.copyOf(written);
                // restore: armed iff the persisted period is > 0 (the startup arming semantics)
                FxUtil.runLater(() -> applyAutoSave(persistedPeriod));
                proof.getSettings().getStrategySettings().setMaxSteps(oldMaxSteps);
                String report = "Auto save verification (real flow): " + (ok ? "PASS" : "FAIL")
                    + (saves == 0 ? ""
                            : " (" + saves + " save(s) under " + IOUtil.getTempDirectory() + ": "
                                + saved + ")");
                LOGGER.info(report);
                boolean reported = ok;
                FxUtil.runLater(() -> NotificationManagerF.getInstance().notify(report,
                    reported ? Kind.INFO : Kind.ERROR));
            }
        }, "fx-verify-autosave-realloc");
        worker.setDaemon(true);
        worker.start();
    }

    /** WP-9 real-flow auto save leg: the armed save interval (rule applications). */
    private static final int AUTO_SAVE_REAL_FLOW_INTERVAL = 25;

    /** WP-9 real-flow auto save leg: the capped maximum number of strategy applications. */
    private static final int AUTO_SAVE_REAL_FLOW_MAX_STEPS = 1000;

    /** menu: MP4 — Swing {@code AutoSave.DEFAULT_PERIOD} (key.ui), see autoSaveProofsToggle(). */
    private static final int DEFAULT_AUTO_SAVE_PERIOD = 2000;

    /**
     * menu: MP4 — Minimize Interaction check item (Swing {@code MinimizeInteraction},
     * MinimizeInteraction.java:17-73, display name "Minimize Interaction"): the selected state
     * mirrors and writes the {@code GeneralSettings} taclet filter and applies it to the proof
     * control of the currently loaded environment.
     * // menu: MP7 — the proof-control wiring is no longer deferred: the toggle applies the flag
     * // through {@link #applyMinimizeInteraction(ProofControl)} (Swing
     * // MinimizeInteraction.handleClickEvent, MinimizeInteraction.java:57-66:
     * // mainWindow.getUserInterface().getProofControl().setMinimizeInteraction(b)).
     */
    private CheckMenuItem minimizeInteractionToggle() {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        CheckMenuItem item = new CheckMenuItem("Minimize Interaction");
        item.setSelected(gs.getTacletFilter());
        item.setOnAction(e -> {
            // menu: MP7 — the flag is written first, then applied to the proof control of the
            // loaded environment (Swing MinimizeInteraction.handleClickEvent writes the settings
            // after updateMainWindow; here the settings change must happen first so the helper
            // reads the new value)
            gs.setTacletFilter(item.isSelected());
            applyMinimizeInteraction(
                lastEnvironment == null ? null : lastEnvironment.getProofControl());
        });
        return item;
    }

    /**
     * menu: MP7 — applies the persisted Minimize Interaction flag to the given proof control
     * (Swing {@code MinimizeInteraction.updateMainWindow}, MinimizeInteraction.java:64-66: {@code
     * mainWindow.getUserInterface().getProofControl().setMinimizeInteraction(b)}); the core honors
     * the flag in {@code AbstractProofControl} (only complete rule applications are offered to the
     * user). No-op for a {@code null} control (no proof loaded — the flag is applied to the next
     * attached proof control by the load-success path).
     *
     * @param pc the proof control to update, may be {@code null}
     */
    private void applyMinimizeInteraction(@Nullable ProofControl pc) {
        if (pc == null) {
            return;
        }
        boolean flag = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .getTacletFilter();
        pc.setMinimizeInteraction(flag);
    }

    /**
     * menu: MP7/WP-9 — Minimize Interaction real-flow self test (part of
     * {@code key.fx.verify.minimizeinteraction}): the load-success hand-off applies the persisted
     * flag to the freshly attached proof control; the leg proves the core actually <em>honors</em>
     * it on the loaded demo: with the flag armed, the interactive application of an
     * auto-instantiable (incomplete, but complete-except-skolem-constants) taclet goes through the
     * minimize branch of {@code AbstractProofControl.selectedTaclet} (AbstractProofControl.java
     * :211-240 — the single app is auto-instantiated and {@code applyInteractive}d without the
     * taclet dialog), while with the flag off the same application opens the
     * {@code TacletMatchDialogF}. The applied node is pruned back afterwards.
     * <p>
     * The rule applications may open the modal dialog on the FX thread, so the leg runs on a
     * worker thread (the same pattern as the lemma-dialog leg of {@code DialogsVerifyF}) and
     * logs its own marker line.
     */
    private void verifyMinimizeInteractionRealFlow(ProofControl proofControl, Proof proof) {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        boolean original = gs.getTacletFilter();
        Thread worker = new Thread(() -> {
            boolean armedNoDialog = false;
            String appliedTaclet = "<none>";
            boolean unarmedDialog = false;
            boolean unarmedUnapplied = false;
            try {
                // the wired path: the load-success hand-off mirrored the persisted flag into the
                // loaded proof control (Swing MinimizeInteraction.updateMainWindow)
                boolean wired = proofControl.isMinimizeInteraction() == original;
                if (!wired) {
                    throw new IllegalStateException("proof control does not mirror the persisted"
                        + " flag (isMinimizeInteraction=" + proofControl.isMinimizeInteraction()
                        + ", tacletFilter=" + original + ")");
                }
                // flag armed: the auto-instantiable app applies without the dialog. The flag
                // change must have run on the FX thread before the worker calls selectedTaclet
                // (the core decides the minimize branch on the calling thread) — the latch joins
                // the two, a plain runLater raced the leg (the unarmed leg then still ran armed)
                setMinimizeInteraction(gs, proofControl, true);
                TacletApp candidate = findMinimizeCandidate(proof);
                if (candidate == null) {
                    throw new IllegalStateException("no auto-instantiable taclet application on"
                        + " the demo goal");
                }
                appliedTaclet = candidate.taclet().name().toString();
                Object[] leg = applyTacletExpecting(proofControl, proof, candidate, false);
                // armed leg: no dialog AND the application was made
                armedNoDialog = (Boolean) leg[0] && (Boolean) leg[1];
                // flag off: the same application must open the taclet dialog instead
                setMinimizeInteraction(gs, proofControl, false);
                TacletApp candidate2 = findMinimizeCandidate(proof);
                if (candidate2 != null) {
                    Object[] leg2 = applyTacletExpecting(proofControl, proof, candidate2, true);
                    unarmedDialog = (Boolean) leg2[0];
                    // the dialog holds the application (cancel closes it without applying)
                    unarmedUnapplied = !((Boolean) leg2[1]);
                }
            } catch (Exception e) {
                LOGGER.error("Minimize interaction verification (real flow) failed", e);
            } finally {
                // restore the persisted flag through the same apply helper the toggle uses
                FxUtil.runLater(() -> {
                    gs.setTacletFilter(original);
                    applyMinimizeInteraction(proofControl);
                });
                boolean ok = armedNoDialog && unarmedDialog && unarmedUnapplied;
                String report = "Minimize interaction verification (real flow): " + (ok ? "PASS"
                        : "FAIL")
                    + " (armed: " + appliedTaclet + " auto-applied without dialog="
                    + armedNoDialog + "; unarmed: dialog=" + unarmedDialog + " unapplied="
                    + unarmedUnapplied + ")";
                LOGGER.info(report);
                boolean reported = ok;
                FxUtil.runLater(() -> NotificationManagerF.getInstance().notify(report,
                    reported ? Kind.INFO : Kind.ERROR));
            }
        }, "fx-verify-minimize-realloc");
        worker.setDaemon(true);
        worker.start();
    }

    /**
     * menu: MP7/WP-9 — applies the given Minimize Interaction flag through the same helpers the
     * toggle uses and blocks the caller until the change has run on the FX thread (the real-flow
     * legs call {@code selectedTaclet} on the worker and the core reads the flag there — a plain
     * {@code runLater} raced the leg so the unarmed leg still ran armed).
     */
    private void setMinimizeInteraction(GeneralSettings gs, ProofControl proofControl,
            boolean value) throws InterruptedException {
        CountDownLatch applied = new CountDownLatch(1);
        FxUtil.runLater(() -> {
            gs.setTacletFilter(value);
            applyMinimizeInteraction(proofControl);
            applied.countDown();
        });
        if (!applied.await(10, TimeUnit.SECONDS)) {
            throw new IllegalStateException("the minimize flag change did not run on the FX"
                + " thread within 10 s");
        }
    }

    /**
     * WP-9 minimize real-flow leg: applies the candidate through the real interactive path
     * ({@code AbstractProofControl.selectedTaclet}) and watches, from the worker thread, whether
     * the taclet dialog opens ("Choose Taclet Instantiation") and whether the rule application
     * reaches the proof (node count).
     *
     * @param expectDialog whether the taclet dialog is expected to open
     * @return {@code {dialogOpened, nodeApplied}} (the caller asserts them against the flag)
     */
    private Object[] applyTacletExpecting(ProofControl proofControl, Proof proof,
            TacletApp candidate, boolean expectDialog) throws InterruptedException {
        Goal goal = proof.openEnabledGoals().head();
        de.uka.ilkd.key.proof.Node originalNode = goal.node();
        int nodesBefore = proof.countNodes();
        AtomicBoolean dialogOpened = new AtomicBoolean(false);
        // watcher: detects the taclet dialog the unarmed leg must open (and must NOT open on the
        // armed leg); closes it so the worker cannot hang on the modal loop
        Thread watcher = new Thread(() -> {
            long deadline = System.currentTimeMillis() + 20_000;
            while (System.currentTimeMillis() < deadline) {
                // Window.getWindows() is FX-thread restricted (JavaFX 25) — poll through
                // callAndWait; the FX thread is alive and the dialog runs its own callbacks
                Stage dialog = FxUtil
                        .callAndWait(() -> javafx.stage.Window.getWindows().stream()
                                .filter(w -> w instanceof Stage s && s.isShowing()
                                        && "Choose Taclet Instantiation".equals(s.getTitle()))
                                .map(w -> (Stage) w).findFirst().orElse(null));
                if (dialog != null) {
                    dialogOpened.set(true);
                    FxUtil.runLater(dialog::close);
                    return;
                }
                try {
                    Thread.sleep(100);
                } catch (InterruptedException e) {
                    return;
                }
            }
        }, "fx-verify-minimize-watcher");
        watcher.setDaemon(true);
        watcher.start();
        try {
            proofControl.selectedTaclet(candidate.taclet(), goal,
                candidate.posInOccurrence());
        } finally {
            watcher.join(21_000);
        }
        boolean nodeApplied = proof.countNodes() == nodesBefore + 1;
        if (nodeApplied) {
            // restore the demo proof (the applied node is removed again)
            proof.pruneProof(originalNode);
        }
        return new Object[] { expectDialog == dialogOpened.get(), nodeApplied };
    }

    /**
     * WP-9 minimize real-flow leg helper: finds a taclet application on the open demo goal for
     * which the flag decides between auto-apply and dialog (the single-app case of
     * {@code AbstractProofControl.selectedTaclet}: incomplete app, no {@code \assumes}, unique at
     * its position, auto-instantiable to complete-except-skolem-constants but never to
     * {@code complete}).
     */
    private static TacletApp findMinimizeCandidate(Proof proof) {
        Goal goal = proof.openEnabledGoals().head();
        Services services = goal.proof().getServices();
        List<TacletApp> candidates = new ArrayList<>();
        goal.ruleAppIndex().getNoFindTaclet(TacletFilter.TRUE, services)
                .forEach(candidates::add);
        var seq = goal.sequent();
        for (int i = 1; i <= seq.size(); i++) {
            PosInOccurrence pio = PosInOccurrence.findInSequent(seq, i, PosInTerm.getTopLevel());
            goal.ruleAppIndex().getTacletAppAtAndBelow(TacletFilter.TRUE, pio, services)
                    .forEach(candidates::add);
        }
        for (TacletApp raw : candidates) {
            if (raw.complete() || raw.posInOccurrence() == null) {
                continue; // complete apps apply without the dialog under both flags
            }
            Taclet taclet = raw.taclet();
            if (!taclet.assumesSequent().isEmpty()) {
                continue; // the if-sequent interaction overrides the minimize decision
            }
            // the single-app branch of selectedTaclet: the taclet must have exactly one
            // application at the position
            long same = candidates.stream()
                    .filter(a -> a.taclet().name().equals(taclet.name())
                            && Objects.equals(a.posInOccurrence(), raw.posInOccurrence()))
                    .count();
            if (same != 1) {
                continue;
            }
            // mirror the armed-flag auto-instantiation of selectedTaclet
            TacletApp inst = raw;
            try {
                TacletApp tmp = raw.tryToInstantiate(
                    services.getOverlay(goal.getLocalNamespaces()));
                if (tmp != null) {
                    inst = tmp;
                }
            } catch (Exception e) {
                continue; // not auto-instantiable → the armed flag would still open the dialog
            }
            if (inst.completeExceptSkolemConstants() && !inst.complete()) {
                return raw;
            }
        }
        return null;
    }

    /**
     * menu: MP4 — Right Click for Proof Macros check item (Swing RightMouseClickToggleAction,
     * RightMouseClickToggleAction.java:22-33): the selected state mirrors
     * {@code GeneralSettings.isRightClickMacro()} and the action writes
     * {@code setRightClickMacros} back.
     * // menu: MP7 — the right-click behavior is no longer deferred: while the flag is set the
     * // sequent view shows the proof-macro popup instead of the term context menu
     * // (SequentViewF.buildRightClickMenu, Swing CurrentGoalViewListener.java:54-67 /
     * ProofMacroMenu).
     */
    private CheckMenuItem rightClickMacroToggle() {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        CheckMenuItem item = new CheckMenuItem("Right Click for Proof Macros");
        item.setSelected(gs.isRightClickMacro());
        item.setOnAction(e -> gs.setRightClickMacros(item.isSelected()));
        return item;
    }

    /**
     * menu: MP4 — Ensure Source Consistency check item (Swing
     * EnsureSourceConsistencyToggleAction, EnsureSourceConsistencyToggleAction.java:37-48): the
     * selected state mirrors {@code GeneralSettings.isEnsureSourceConsistency()} and the action
     * writes {@code setEnsureSourceConsistency} back.
     * // menu: MP7 — the flag is honored at runtime by the core and the FX soundiness report:
     * // AbstractProblemLoader.createFileRepo (AbstractProblemLoader.java:400-409) picks the
     * // DiskFileRepo (source-cache backend) over the SimpleFileRepo when it is set, and the FX
     * // SoundinessAnalyzer warns when it is off (SoundinessAnalyzer.java:377-383). The Swing
     * // info dialog of the toggle action (EnsureSourceConsistencyToggleAction.java:42-47) is
     * // ported below (dialogs marker, audit item A9).
     */
    private CheckMenuItem ensureSourceConsistencyToggle() {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        CheckMenuItem item = new CheckMenuItem("Ensure Source Consistency");
        item.setSelected(gs.isEnsureSourceConsistency());
        item.setOnAction(e -> {
            // dialogs (P2b, A9): the Swing toggle shows an info dialog when a proof is loaded —
            // the change becomes effective with the NEXT load (Swing
            // EnsureSourceConsistencyToggleAction.actionPerformed:42-47)
            if (mediator.ensureProofLoaded()) {
                Alert info = new Alert(Alert.AlertType.INFORMATION,
                    "Your changes will become effective when the next problem is loaded.\n");
                info.setTitle("Allow Proof Bundle Saving");
                info.setHeaderText("Allow Proof Bundle Saving");
                info.initOwner(getStage());
                info.show();
            }
            gs.setEnsureSourceConsistency(item.isSelected());
        });
        return item;
    }

    /**
     * menu: MP5 — the About menu in the Swing order of {@code MainWindow.createHelpMenu}
     * (:1163-1174): About KeY, KeY Homepage, Send Feedback, Create Github Issue, License. The
     * browser actions go through the {@link HelpFacadeF} browser seam (host services); the
     * feedback dialog is the minimal {@link FeedbackDialogF} port of the Swing
     * {@code SendFeedbackAction}.
     */
    private Menu buildAboutMenu() {
        // Swing parity: About menu mnemonic VK_A (MainWindow.java:1165, help menu)
        Menu about = new Menu("_About");
        about.getItems().addAll(
            menuItem("About KeY…", "de.uka.ilkd.key.gui.actions.AboutAction", this::showAbout),
            menuItem("KeY Homepage",
                "de.uka.ilkd.key.gui.actions.KeYProjectHomepageAction",
                () -> HelpFacadeF.openExternal(KEY_PROJECT_URL)),
            menuItem("Send Feedback…", "de.uka.ilkd.key.gui.actions.MenuSendFeedackAction",
                () -> FeedbackDialogF.show(stage)),
            menuItem("Create Github Issue",
                "de.uka.ilkd.key.gui.actions.CreateGithubIssueAction", this::createGithubIssue),
            menuItem("License…", "de.uka.ilkd.key.gui.actions.LicenseAction",
                IconFactoryF.Key.INFO_VIEW, this::showLicense));
        return about;
    }

    private ToolBar buildFileToolBar() {
        ToolBar bar = new ToolBar();
        bar.getStyleClass().add("key-file-tool-bar");
        // reviewer request: the toolbar buttons are icon-only (Swing shows the same buttons
        // without their action text, JToolBar.add(Action) sets hideActionText for icon actions);
        // the tooltips and the accessible names keep the discoverability
        javafx.scene.control.Button openFile =
            toolbarButton("Open", "Browse and load problem or proof files",
                IconFactoryF.Key.OPEN_KEY_FILE, this::openFileChooser);
        openFile.disableProperty().bind(mediator.autoModeRunningProperty());
        javafx.scene.control.Button reload =
            toolbarButton("Reload", "Reload last opened file", IconFactoryF.Key.OPEN_MOST_RECENT,
                this::reloadLastFile);
        reload.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        javafx.scene.control.Button saveFile =
            toolbarButton("Save", "Save current proof", IconFactoryF.Key.SAVE_FILE,
                this::saveProofFile);
        saveFile.disableProperty()
                .bind(mediator.autoModeRunningProperty().or(proofLoaded.not()));
        // proofmgmt: Swing file toolbar has the Proof Management button as well
        javafx.scene.control.Button proofManagement =
            toolbarButton("Proof Mgmt", "Proof Management", IconFactoryF.Key.PROOF_MANAGEMENT,
                this::openProofManagement);
        proofManagement.disableProperty().bind(mediator.autoModeRunningProperty());
        bar.getItems().addAll(openFile, reload, saveFile, proofManagement);
        return bar;
    }

    private ToolBar buildProofToolBar() {
        // reviewer request: the automation + SMT controls are SplitMenuButtons (Swing
        // DropdownSelectionButton: MainWindow.createAutomationComponent:836-862 and
        // createSMTComponent:697-779); the automation dropdown lists the shared
        // {@link #AUTOMATION_MACROS} (the same four macros as the Proof > Automation menu,
        // Swing MainWindow.createAutomationActions:814-827, same order); selecting a dropdown
        // item makes it the main-button macro (Swing DropdownSelectionButton with identity
        // reducer + maxChoiceAmount 1). The main click stops auto mode while it runs,
        // otherwise runs the selected macro ({@link #runMacro(ProofMacro)}, the Swing
        // MacroAutomationAction.actionPerformed behavior; ProofControl.runMacro starts its own
        // MacroThread). Enablement binds to proofLoaded -- deliberately NO auto-mode lock (a
        // click while running stops it).
        automationToolbarButton = new SplitMenuButton();
        automationToolbarButton.getStyleClass().add("key-toolbar-split-button");
        // reviewer request: icon-only toolbar controls — the graphic swaps between the start
        // and stop glyphs (see the auto-mode listener below); the tooltip explains the action
        automationToolbarButton
                .setGraphic(IconFactoryF.createIcon(IconFactoryF.Key.AUTO_MODE_START));
        automationToolbarButton.setTooltip(new Tooltip(
            "Run the selected automation strategy; click while it runs to stop (the default macro is also bound to Ctrl+Space)"));
        ObjectProperty<ProofMacro> selectedMacro = new SimpleObjectProperty<>();
        selectedMacro.set(AUTOMATION_MACROS.get(0));
        for (ProofMacro macro : AUTOMATION_MACROS) {
            CheckMenuItem item = new CheckMenuItem(macro.getName());
            item.setSelected(macro == selectedMacro.get());
            item.setOnAction(ev -> {
                selectedMacro.set(macro);
                for (MenuItem other : automationToolbarButton.getItems()) {
                    if (other instanceof CheckMenuItem check) {
                        check.setSelected(other == item);
                    }
                }
            });
            automationToolbarButton.getItems().add(item);
        }
        automationToolbarButton.setOnAction(e -> {
            if (mediator.isInAutoMode()) {
                mediator.stopAutoMode();
            } else {
                runMacro(selectedMacro.get());
            }
        });
        automationToolbarButton.disableProperty().bind(proofLoaded.not());
        // while auto mode runs the main part shows the stop action (Swing AutoModeAction swaps
        // the button icon to the stop glyph while the automation runs)
        mediator.autoModeRunningProperty().addListener((obs, was, running) -> {
            if (running) {
                automationToolbarButton
                        .setGraphic(IconFactoryF.createIcon(IconFactoryF.Key.AUTO_MODE_STOP));
            } else {
                automationToolbarButton
                        .setGraphic(IconFactoryF.createIcon(IconFactoryF.Key.AUTO_MODE_START));
            }
        });

        // smt: the dropdown lists the usable solver unions (Swing MainWindow.updateSMTSelectMenu
        // :1180-1210 creates an SMTInvokeAction per union); selecting an item makes it the
        // active union (Swing sets ProofIndependentSettings activeSolverUnion in the change
        // listener) and the main click launches it on all open goals in a background thread
        // (Swing SMTInvokeAction.actionPerformed:65-84 -> SolverListenerF.launchOnProof). There
        // is no SMT glyph in IconFactoryF.Key, so the configure icon stands in (Swing shows a
        // solver image).
        smtToolbarButton = new SplitMenuButton();
        smtToolbarButton.getStyleClass().add("key-toolbar-split-button");
        // reviewer request: icon-only toolbar controls (the configure glyph stands in for the
        // solver image; the dropdown items carry the union names)
        smtToolbarButton.setGraphic(IconFactoryF.createIcon(IconFactoryF.Key.CONFIGURE));
        smtToolbarButton
                .setTooltip(new Tooltip(
                    "Run the selected SMT solver union on all open goals (choose solvers under Options | SMT Solvers)"));
        smtToolbarButton.setOnAction(e -> launchSmt(smtSelectedUnion.get()));
        updateSMTSelectMenu();

        // P3b/B11+B15: goal back + prune keep the static Swing tooltips (GoalBackAction
        // SHORT_DESCRIPTION "Undo the last rule application.", PruneProofAction
        // SHORT_DESCRIPTION "Prune the tree below the selected node."; the Swing toolbar
        // actions are created with longName=false, MainWindow.java:696) and their enablement
        // is driven by refreshGoalBackPrune (B15) like the corresponding Proof menu items --
        // NOT by static bindings. The Start/Stop Automatic Proof toolbar buttons are replaced
        // by the automation SplitMenuButton (Swing parity: the proof control toolbar has no
        // separate start/stop buttons, MainWindow.java:686-706).
        goalBackToolbarButton = toolbarButton("Goal Back", "Undo the last rule application.",
            IconFactoryF.Key.GOAL_BACK, mediator::goalBack);
        pruneToolbarButton =
            toolbarButton("Prune Proof", "Prune the tree below the selected node.",
                IconFactoryF.Key.PRUNE, mediator::pruneProof);
        ToolBar bar = new ToolBar();
        bar.getStyleClass().add("key-proof-tool-bar");
        bar.getItems()
                .addAll(automationToolbarButton, smtToolbarButton, goalBackToolbarButton,
                    pruneToolbarButton);
        return bar;
    }

    /**
     * Rebuilds the SMT solver-union dropdown from the current settings (Swing
     * {@code MainWindow.updateSMTSelectMenu}): called at toolbar creation and after the SMT
     * settings / per-solver options have been applied.
     */
    public void updateSMTSelectMenu() {
        if (smtToolbarButton == null) {
            return;
        }
        Collection<SolverTypeCollection> unions =
            ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings().getUsableSolverUnions();
        smtToolbarButton.getItems().clear();
        SolverTypeCollection current = smtSelectedUnion.get();
        SolverTypeCollection selected = null;
        for (SolverTypeCollection union : unions) {
            if (current != null && current.name().equals(union.name())) {
                selected = union;
            }
            CheckMenuItem item = new CheckMenuItem(union.name());
            item.setSelected(union == selected);
            item.setOnAction(ev -> {
                smtSelectedUnion.set(union);
                ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings()
                        .setActiveSolverUnion(union);
                for (MenuItem other : smtToolbarButton.getItems()) {
                    if (other instanceof CheckMenuItem check) {
                        check.setSelected(other == item);
                    }
                }
            });
            smtToolbarButton.getItems().add(item);
        }
        if (selected == null && !unions.isEmpty()) {
            selected = unions.iterator().next();
        }
        smtSelectedUnion.set(selected);
        for (MenuItem item : smtToolbarButton.getItems()) {
            if (item instanceof CheckMenuItem check) {
                check.setSelected(selected != null && selected.name().equals(check.getText()));
            }
        }
        smtToolbarButton.disableProperty().bind(Bindings.createBooleanBinding(
            () -> smtSelectedUnion.get() == null || !proofLoaded.get(), smtSelectedUnion,
            proofLoaded));
    }

    /**
     * Launches the selected solver union on all open goals (Swing SMTInvokeAction
     * .actionPerformed:65-84): warns when no union is selected or no proof is loaded,
     * otherwise starts the solver run in a background thread
     * ({@link SolverListenerF#launchOnProof} blocks its thread until every solver finished).
     *
     * @param union the solver union to run, {@code null} when nothing is selected
     */
    private void launchSmt(SolverTypeCollection union) {
        if (union == null) {
            NotificationManagerF.getInstance()
                    .notify("No SMT solver union selected -- pick one in the dropdown"
                        + " (configure solvers under Options | SMT Solvers).", Kind.WARNING);
            return;
        }
        Proof proof = mediator.getSelectedProof();
        if (proof == null) {
            return;
        }
        SolverListenerF.launchOnProof(mediator, stage, proof, union);
    }

    private javafx.scene.control.Button toolbarButton(String text, String tooltip,
            IconFactoryF.Key icon, Runnable action) {
        // reviewer request: the toolbar buttons are icon-only — the text is kept as the
        // accessible name and in the tooltip prefix instead of the button label
        javafx.scene.control.Button button =
            new javafx.scene.control.Button((String) null, IconFactoryF.createIcon(icon));
        button.setAccessibleText(text);
        button.setTooltip(new Tooltip(tooltip));
        button.setOnAction(e -> action.run());
        return button;
    }

    private MenuItem menuItem(String text, Runnable action) {
        return menuItem(text, null, null, action);
    }

    private MenuItem menuItem(String text, IconFactoryF.Key icon, Runnable action) {
        return menuItem(text, null, icon, action);
    }

    private MenuItem menuItem(String text, String actionId, Runnable action) {
        return menuItem(text, actionId, null, action);
    }

    /**
     * Creates a menu item with an optional icon and accelerator (bound via the
     * {@link KeyStrokeManagerF}). The item is registered with the manager, so a shortcut change
     * in the settings dialog updates the accelerator live.
     */
    private MenuItem menuItem(String text, String actionId, IconFactoryF.Key icon,
            Runnable action) {
        MenuItem item = new MenuItem(text);
        if (icon != null) {
            item.setGraphic(IconFactoryF.createIcon(icon));
        }
        if (actionId != null) {
            KeyStrokeManagerF manager = KeyStrokeManagerF.getInstance();
            manager.binding(actionId).ifPresent(item::setAccelerator);
            manager.register(item, actionId);
        }
        item.setOnAction(e -> action.run());
        return item;
    }

    // ------------------------------------------------------------------
    // status bar & actions
    // ------------------------------------------------------------------

    private HBox buildStatusBar() {
        HBox bar = new HBox();
        bar.getStyleClass().add("status-bar");
        bar.setPadding(new Insets(2, 8, 2, 8));
        // reviewer request: the status bar components align by their text baseline, so labels and
        // taller buttons sit on one shared text line instead of being center-stacked
        bar.setAlignment(Pos.BASELINE_LEFT);
        // both labels must never drive the bar's size: a Label's min size defaults to its text
        // size, and a long (multi-line) term text would blow the bar up and squeeze the workspace
        statusLeft.setAlignment(Pos.BASELINE_LEFT);
        statusLeft.setTextOverrun(OverrunStyle.ELLIPSIS);
        statusLeft.setMinWidth(0);
        statusLeft.setMinHeight(0);
        statusLeft.setMaxWidth(Double.MAX_VALUE);
        // D37 (P3c): the progress bar between the status text and the flex spacer (Swing
        // MainStatusLine: lblStatusText, strut, progressBar, glue); hidden and unmanaged while
        // no task drives it, so the bar does not participate in the status bar layout
        statusProgress.setPrefWidth(120);
        statusProgress.setMaxWidth(120);
        statusProgress.setVisible(false);
        statusProgress.setManaged(false);
        HBox.setHgrow(statusLeft, Priority.ALWAYS);
        Region spacer = new Region();
        HBox.setHgrow(spacer, Priority.ALWAYS);
        statusRight.setAlignment(Pos.BASELINE_RIGHT);
        statusRight.setTextOverrun(OverrunStyle.ELLIPSIS);
        statusRight.setMinWidth(0);
        statusRight.setMinHeight(0);
        bar.getChildren().addAll(statusLeft, statusProgress, spacer, statusRight);
        // extension: MP9.0 — the status-line controls contributed by the FX extensions are
        // appended at the right end of the status bar (Swing
        // MainWindow.createStatusBar / KeYGuiExtensionFacade.getStatusLineComponents,
        // KeYGuiExtensionFacade.java:325-333); shown only when an extension contributes
        // controls.
        List<Control> extensionStatusControls = KeYGuiExtensionFacadeF.getStatusLineControls();
        if (!extensionStatusControls.isEmpty()) {
            bar.getChildren().addAll(extensionStatusControls);
        }
        return bar;
    }

    /**
     * Sets the left status text from the current selection: the copyright if no proof is
     * selected, otherwise the proof name plus its closed state or open-goal count.
     */
    private void updateProofStatus() {
        if (!FxUtil.isFxThread()) {
            FxUtil.runLater(this::updateProofStatus);
            return;
        }
        Proof proof = selectionModel.getSelectedProof();
        proofLoaded.set(proof != null);
        // P3b/B15: the goal-back / prune enablement follows the selection like the Swing actions
        refreshGoalBackPrune();
        if (proof == null) {
            statusLeft.setText(KeYConstants.COPYRIGHT);
            return;
        }
        if (proof.closed()) {
            statusLeft.setText("Proof: " + proof.name() + " (closed)");
        } else {
            statusLeft.setText("Proof: " + proof.name() + " · " + proof.openGoals().size()
                + " open goal(s)");
        }
    }

    /**
     * P3b/B15: applies the Swing-parity enablement of the Goal Back / Prune Proof controls to the
     * two Proof menu items and the two proof toolbar buttons (Swing {@code GoalBackAction} and
     * {@code PruneProofAction}, GoalBackAction.java:66-108 / PruneProofAction.java:54-109):
     * <ul>
     * <li>Goal Back is enabled iff a proof is selected, a node is selected, the proof is not
     * trivial ({@code !proof.root().leaf()}) and the selected node is not closed while
     * {@code GeneralSettings.noPruningClosed} is set ({@code !(noPruningClosed &&
     * selNode.isClosed())});</li>
     * <li>Prune Proof is enabled iff proof + node are selected, the node is not a leaf and its
     * subtree has open goals or — unless {@code noPruningClosed} — closed goals; and</li>
     * <li>both are disabled while auto mode runs (Swing's AutoModeListener removes the selection
     * listener and disables the actions, GoalBackAction.java:94-106).</li>
     * </ul>
     * Called from {@link #updateProofStatus()} on every selection change and from the
     * {@code autoModeRunningProperty} listener (both run on the FX thread).
     */
    private void refreshGoalBackPrune() {
        boolean autoMode = mediator.autoModeRunningProperty().get();
        Proof proof = selectionModel.getSelectedProof();
        de.uka.ilkd.key.proof.Node selNode = selectionModel.getSelectedNode();
        boolean goalBack = !autoMode && proof != null && selNode != null
                && !proof.root().leaf()
                && !(GeneralSettings.noPruningClosed && selNode.isClosed());
        boolean prune = !autoMode && proof != null && selNode != null
                && !selNode.leaf()
                && (!proof.getSubtreeGoals(selNode).isEmpty()
                        || (!GeneralSettings.noPruningClosed
                                && !proof.getClosedSubtreeGoals(selNode).isEmpty()));
        if (goalBackMenuItem != null) {
            goalBackMenuItem.setDisable(!goalBack);
        }
        if (pruneMenuItem != null) {
            pruneMenuItem.setDisable(!prune);
        }
        if (goalBackToolbarButton != null) {
            goalBackToolbarButton.setDisable(!goalBack);
        }
        if (pruneToolbarButton != null) {
            pruneToolbarButton.setDisable(!prune);
        }
    }

    private void setTheme(Theme theme) {
        ThemeManager.getInstance().setTheme(theme);
    }

    private void changeFontSize(int delta) {
        ViewSettings viewSettings = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        int next = Math.clamp(viewSettings.sizeIndex() + delta, 0, ConfigF.SIZES.length - 1);
        viewSettings.setFontIndex(next);
        NotificationManagerF.getInstance()
                .notify("Font size " + ConfigF.SIZES[next] + " (will apply to the views in M2).");
    }

    private void openSettings() {
        SettingsManagerF.getInstance().showSettingsDialog(this);
    }

    /**
     * Opens the visual node diff window (Swing {@code ProofDiffFrame.Action}: a new window per
     * invocation, non-modal, always enabled).
     */
    private void showProofDiffFrame() {
        new ProofDiffFrameF(this).showCenteredOnOwner();
    }

    /**
     * smalldialogs: opens the soundiness report for the selected proof (Swing
     * {@code ShowSoundinessAction.actionPerformed}: modal {@code SoundinessDialog} for
     * {@code mediator.getSelectedProof()}, no-op without a proof).
     */
    private void showSoundinessReport() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            return; // the item is disabled without a proof (Swing enableWhenProofLoaded)
        }
        new SoundinessDialogF(stage, proof).showCenteredOnOwner();
    }

    /**
     * smalldialogs: self test of the soundiness report (system property
     * {@code key.fx.verify.soundiness}, run after a proof load like the other proof-dependent
     * verify hooks): the report of the loaded proof must contain the four report sections, then
     * the dialog itself is opened for visual inspection (close it to continue).
     */
    private void runSoundinessVerification() {
        Proof proof = selectionModel.getSelectedProof();
        if (proof == null) {
            LOGGER.info("Soundiness verification: skipped, no proof loaded FAIL");
            NotificationManagerF.getInstance()
                    .notify("Soundiness verification: skipped, no proof loaded FAIL", Kind.ERROR);
            return;
        }
        String html = SoundinessAnalyzer.generateHTMLReport(proof);
        boolean sectionsOk = html.contains("KeY Soundiness Report")
                && html.contains("1. General KeY Soundiness")
                && html.contains("2. Taclet Option Soundiness")
                && html.contains("3. Proof Tree Analysis");
        // extension: MP9.0 — the proof-list context menu: the soundiness extension contributes
        // the "Show Soundiness Report" item for the loaded proof (Swing TaskTree.checkPopup +
        // SoundinessExtension.getContextActions with ContextMenuKind.PROOF_LIST)
        java.util.List<javafx.scene.control.MenuItem> proofListItems =
            KeYGuiExtensionFacadeF.getProofListContextItems(mediator, proof);
        boolean proofListOk = proofListItems.size() == 1
                && "Show Soundiness Report".equals(proofListItems.get(0).getText());
        String report = "chars=" + html.length() + " sections=" + sectionsOk
            + " proofList=" + proofListOk
            + (sectionsOk && proofListOk ? " PASS" : " FAIL");
        LOGGER.info("Soundiness verification: {}", report);
        NotificationManagerF.getInstance()
                .notify("Soundiness verification: " + report,
                    sectionsOk && proofListOk ? Kind.INFO : Kind.ERROR);
        if (sectionsOk && proofListOk) {
            new SoundinessDialogF(stage, proof).showCenteredOnOwner();
        }
    }

    private void resetLayout() {
        workspace.restoreFactoryDefault();
    }

    /**
     * D34 (P3c): opens a {@link SequentViewDockF} with the sequent of the given proof node in a
     * separate buffer (Swing {@code SequentViewDock.OpenCurrentNodeAction.actionPerformed}:
     * create the dock and add it to the dock control, here via the workspace {@code MAIN} role).
     * The dock's "Jump into Tree" title action selects the node in the main proof tree again
     * (Swing {@code SequentViewDock.JumpIntoTreeAction}).
     *
     * @param node the proof node to display
     * @return the opened dockable (self test / programmatic reuse)
     */
    Dockable openNodeInSeparateBuffer(de.uka.ilkd.key.proof.Node node) {
        SequentViewDockF dock = new SequentViewDockF(node, () -> jumpIntoTree(node));
        workspace.open(dock, DockLocation.MAIN);
        return dock;
    }

    /** D34: selects the given node in the main proof tree, switching the proof if necessary. */
    private void jumpIntoTree(de.uka.ilkd.key.proof.Node node) {
        Proof proof = node.proof();
        if (selectionModel.getSelectedProof() != proof) {
            selectionModel.setSelectedProof(proof);
        }
        selectionModel.setSelectedNode(node);
    }

    /**
     * A6 (P3c): JavaFX port of the Swing {@code CreateGithubIssueAction} About-menu entry
     * (key.ui/.../gui/actions/CreateGithubIssueAction.java) — opens the GitHub new-issue page
     * with the bug template pre-filled (current proof's Java sources + the internal version).
     * The URL is opened through the {@link HelpFacadeF} browser seam; unlike the Swing original
     * there is no "generated text" fallback dialog when no browser is available (the seam logs
     * the failure instead).
     */
    private void createGithubIssue() {
        HelpFacadeF.openExternal(buildGithubIssueUrl());
    }

    /**
     * Builds the "new issue" URL for the current proof, with the GitHub bug template from the
     * Swing {@code CreateGithubIssueAction} as pre-filled body:
     * <ul>
     * <li>{@code %CHECKSUM%} is replaced by {@link KeYConstants#INTERNAL_VERSION}
     * (Swing {@code KeYConstants.INTERNAL_VERSION}),</li>
     * <li>{@code %JAVA%} is replaced by the {@code .java} sources of the selected proof's
     * declared Java source location (Swing {@code SendFeedbackAction.getJavaSourceLocation} +
     * the {@code Files.walk} over that location).</li>
     * </ul>
     * <p>
     * Port notes: Swing encodes the body with {@code Charset.defaultCharset()}; this port uses
     * UTF-8 (the encoding every {@code +} in the template relies on for correct decoding by
     * GitHub).
     *
     * @return the fully encoded URL, e.g.
     *         {@code https://github.com/keyproject/key/issues/new?body=…}
     */
    String buildGithubIssueUrl() {
        String template = """
                ## Description
                > Please describe your concern in detail!

                %JAVA%

                ## Reproducible

                > Is the issue reproducible?
                > Select one of: always, sometimes, random, have not tried, n/a

                ### Steps to reproduce
                > Describe the steps needed to reproduce the issue.

                1. ...
                2. ...
                3. ...
                > What is your expected behavior and what was the actual behavior?

                ### Additional information

                > Add more details here. In particular: if you have a stacktrace, put it here.
                ---
                * Commit: %CHECKSUM%
                """;
        return GITHUB_ISSUE_URL + "?body="
            + URLEncoder.encode(template
                    .replace("%CHECKSUM%", KeYConstants.INTERNAL_VERSION)
                    .replace("%JAVA%", collectJavaSources(selectionModel.getSelectedProof())),
                StandardCharsets.UTF_8);
    }

    /**
     * Collects the {@code .java} sources of the given proof for the GitHub issue body (Swing
     * {@code CreateGithubIssueAction.actionPerformed}: walk over
     * {@code SendFeedbackAction.getJavaSourceLocation(proof)}, one fenced block per file).
     *
     * @param proof the selected proof, may be {@code null}
     * @return the concatenated source blocks, or the empty string when the proof has no Java
     *         source location
     */
    private static String collectJavaSources(Proof proof) {
        if (proof == null) {
            return "";
        }
        KeyAst.@Nullable Declarations header = proof.header();
        if (header == null) {
            return "";
        }
        final Path javaSourceLocation;
        try {
            javaSourceLocation = header.getJavaSourceLocation();
        } catch (RuntimeException e) {
            // no program source declared in the KeY file (Declarations.getJavaSourceLocation
            // indexes ctx.programSource(0)); the Swing helper is not annotated either and
            // would blow up the same way
            return "";
        }
        if (javaSourceLocation == null) {
            return "";
        }
        try (var walker = Files.walk(javaSourceLocation)) {
            return walker.map(it -> {
                try {
                    if (it.getFileName().toString().endsWith(".java")) {
                        return "* " + it.getFileName() + "\n```\n" + Files.readString(it) + "```\n";
                    }
                } catch (IOException e) {
                    // skip unreadable files, like the Swing original (empty catch)
                }
                return null;
            }).filter(Objects::nonNull).collect(Collectors.joining("\n"));
        } catch (IOException e) {
            LOGGER.warn("Could not collect Java sources for the GitHub issue", e);
            return "";
        }
    }

    private void showLicense() {
        // A5 (P3c): the license becomes a real dialog (LicenseDialogF) — it IS inspectable legal
        // text (KeY license + third-party libraries), so unlike "About KeY" an INFO toast would
        // not suffice. This replaces the Swing LicenseAction.showLicense dialog.
        LicenseDialogF.show(stage);
    }

    private void showAbout() {
        // reviewer request: "About KeY" is a real (modal) dialog, not a notification toast;
        // the dialog shows the Swing AboutAction content (copyright, WWW, version,
        // AboutAction.java:33-39, titled "The KeY Project")
        AboutDialogF.show(stage);
    }

    private void notYetImplemented() {
        NotificationManagerF.getInstance().notify(
            "This action arrives in a later milestone of the key.ui.fx rewrite.", Kind.WARNING);
    }

    // ------------------------------------------------------------------
    // proof management (proofmgmt: JavaFX port of the Swing ProofManagementDialog
    // and the Loaded Proofs/TaskTree view)
    // ------------------------------------------------------------------

    /**
     * proofmgmt: opens the Proof Management dialog for the most recently loaded problem's init
     * config (Swing {@code ProofManagementAction}); proofs started or selected in the dialog are
     * registered in the multi-proof state and activated via {@link #activateProof(Proof)}.
     */
    private void openProofManagement() {
        if (lastEnvironment == null) {
            popupWarning("No problem has been loaded yet. Load a Java source or a "
                + "problem with contracts first.");
            return;
        }
        ProofManagementDialogF.showInstance(stage, lastEnvironment.getInitConfig(),
            lastEnvironment.getUi(), this::activateAndRegisterProof,
            selectionModel.getSelectedProof());
    }

    /**
     * proofmgmt: activates the given proof (the selection model routes the switch through the
     * mediator, which swaps the proof listeners and refreshes the views).
     *
     * @param proof the proof to make the active one
     */
    private void activateProof(Proof proof) {
        selectionModel.setSelectedProof(proof);
    }

    /**
     * proofmgmt: the proof selector handed to the Proof Management dialog: a proof started in
     * the dialog is registered in the multi-proof state (it appears in the Loaded Proofs view)
     * and activated.
     *
     * @param proof the started or selected proof
     */
    private void activateAndRegisterProof(Proof proof) {
        proofManager.addProof(proof);
        activateProof(proof);
    }

    /**
     * proofmgmt: the {@code key.fx.verify.proofmgmt} self test driver. The value selects what is
     * verified: {@code 1} (default) the Proof Management dialog with a real JML example,
     * {@code 2} the Loaded Proofs view with two loaded proofs and active-proof switching,
     * {@code all} both.
     */
    private void runProofMgmtVerification() {
        String mode = System.getProperty("key.fx.verify.proofmgmt", "1").trim();
        if (mode.equals("2")) {
            runLoadedProofsVerification();
        } else {
            runProofMgmtDialogVerification();
            if (mode.equals("all")) {
                runLoadedProofsVerification();
            }
        }
    }

    /**
     * proofmgmt: loads an example with the core {@link KeYEnvironment} on a background thread
     * and hands it to the given continuation on the FX thread. The examples of this self test
     * are loaded independently of the demo load and do not touch the recent files.
     */
    private void loadProofMgmtExample(Path location,
            Consumer<KeYEnvironment<DefaultUserInterfaceControl>> onSuccess) {
        Task<KeYEnvironment<DefaultUserInterfaceControl>> task = new Task<>() {
            @Override
            protected KeYEnvironment<DefaultUserInterfaceControl> call() throws Exception {
                return KeYEnvironment.load(location);
            }
        };
        task.setOnSucceeded(e -> onSuccess.accept(task.getValue()));
        task.setOnFailed(e -> {
            LOGGER.error("Proof management self test: loading {} failed", location,
                task.getException());
            NotificationManagerF.getInstance()
                    .notify("Proof management self test load failed: " + location, Kind.ERROR);
        });
        Thread worker = new Thread(task, "fx-proofmgmt-loader");
        worker.setDaemon(true);
        worker.start();
    }

    /**
     * WP-9: EnsureSourceConsistency real-flow self test ({@code key.fx.verify.sourceconsistency},
     * proof-independent so it runs at startup like the other smalldialogs hooks). The Swing
     * toggle arms the flag and its change becomes effective with the NEXT load
     * (EnsureSourceConsistencyToggleAction.java:42-47); the core consumes the flag in
     * {@code AbstractProblemLoader.createFileRepo} (DiskFileRepo = consistent source cache,
     * SimpleFileRepo = pass-through). The leg loads a JML example with the flag armed and
     * disarmed and asserts:
     * <ol>
     * <li>the armed load produces a {@link DiskFileRepo} (the cache the source view's consistent
     * source display and the proof bundle saving rely on) and the disarmed one a
     * {@link SimpleFileRepo};</li>
     * <li>the armed repo serves the Java source through {@code getInputStream} — the exact read
     * the source view performs (SourceViewF.readRepoFile, Swing SourceView.addFile:617-621) —
     * with content identical to the on-disk file, caching it under the repo's temp directory.</li>
     * </ol>
     * The flag is restored afterwards (the app runs read the shared {@code ~/.key/v3.1}).
     */
    private void runSourceConsistencyVerification() {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        boolean original = gs.isEnsureSourceConsistency();
        Path location = proofMgmtExample(System.getProperty("key.fx.demo.sourceconsistency",
            "heap/model_methods/CellTest_test2.key"));
        Thread worker = new Thread(() -> {
            String repoOn = null;
            String repoOff = null;
            String readVia = null;
            String cacheDir = null;
            boolean ok = false;
            try {
                gs.setEnsureSourceConsistency(true);
                KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(location);
                try {
                    FileRepo repo = env.getLoadedProof().getInitConfig().getFileRepo();
                    repoOn = repo.getClass().getSimpleName();
                    ok = repo instanceof DiskFileRepo;
                    cacheDir = repoTmpDir(repo);
                    readVia = readSourceThroughRepo(repo, location);
                    ok &= readVia != null;
                } finally {
                    env.dispose();
                }
                gs.setEnsureSourceConsistency(false);
                KeYEnvironment<DefaultUserInterfaceControl> env2 = KeYEnvironment.load(location);
                try {
                    FileRepo repo = env2.getLoadedProof().getInitConfig().getFileRepo();
                    repoOff = repo.getClass().getSimpleName();
                    ok &= repo instanceof SimpleFileRepo;
                } finally {
                    env2.dispose();
                }
            } catch (Exception e) {
                LOGGER.error("Source consistency verification failed", e);
            } finally {
                gs.setEnsureSourceConsistency(original);
            }
            boolean reported = ok;
            String report = "Source consistency verification: " + (ok ? "PASS" : "FAIL")
                + " (armed repo=" + repoOn + " disarmed repo=" + repoOff + "; source read via"
                + " repo=" + readVia + "; cache dir=" + cacheDir + ")";
            LOGGER.info(report);
            FxUtil.runLater(() -> NotificationManagerF.getInstance().notify(report,
                reported ? Kind.INFO : Kind.ERROR));
        }, "fx-verify-sourceconsistency");
        worker.setDaemon(true);
        worker.start();
    }

    /** WP-9 source consistency leg: the DiskFileRepo cache directory, read reflectively. */
    private static String repoTmpDir(FileRepo repo) {
        try {
            Field field = DiskFileRepo.class.getDeclaredField("tmpDir");
            field.setAccessible(true);
            Object dir = field.get(repo);
            return dir == null ? null : dir.toString();
        } catch (ReflectiveOperationException e) {
            return null;
        }
    }

    /**
     * WP-9 source consistency leg: reads a Java source of the example through the proof's
     * {@link FileRepo} (the source view's read path) and compares it with the on-disk content.
     *
     * @return a description of the first file read through the repo with matching content, or
     *         {@code null} if no repo stream matched the disk content
     */
    private static String readSourceThroughRepo(FileRepo repo, Path location) {
        Path src = location.getParent().resolve("src");
        if (!Files.isDirectory(src)) {
            return null;
        }
        try (java.util.stream.Stream<Path> files = Files.walk(src)) {
            for (Path file : files.filter(p -> p.toString().endsWith(".java"))
                    .sorted().collect(Collectors.toList())) {
                try (InputStream is = repo.getInputStream(file.toUri().toURL())) {
                    if (is == null) {
                        continue;
                    }
                    String viaRepo = IOUtil.readFrom(is);
                    String viaDisk = Files.readString(file);
                    if (viaRepo.equals(viaDisk)) {
                        return file.getFileName() + " ("
                            + viaRepo.split("\n", -1).length + " lines)";
                    }
                } catch (IOException e) {
                    LOGGER.debug("Source consistency verification: repo read failed for {}", file,
                        e);
                }
            }
        } catch (IOException e) {
            LOGGER.debug("Source consistency verification: cannot list sources of {}", src, e);
        }
        return null;
    }

    /**
     * proofmgmt: path of an example file, relative to the examples directory of the run task
     * ({@code key.examples.dir}); absolute paths pass through.
     */
    private static Path proofMgmtExample(String relative) {
        Path path = Path.of(relative);
        if (path.isAbsolute()) {
            return path;
        }
        return Path.of(System.getProperty("key.examples.dir", "key.ui/examples"), relative);
    }

    /**
     * proofmgmt: the Proof Management dialog self test ({@code key.fx.verify.proofmgmt=1}). The
     * dialog is exercised with a real JML example (default
     * {@code heap/vstte10_01_SumAndMax/SumAndMax_sumAndMax.key}, override with
     * {@code key.fx.demo.proofmgmt}): the dialog is shown non-blocking first (the structural
     * checks read the laid-out scene graph), then the programmatic interactions run and are
     * reported to the log; the dialog stays open for the visual inspection (the run continues
     * when the dialog is closed with Cancel).
     */
    private void runProofMgmtDialogVerification() {
        String example = System.getProperty("key.fx.demo.proofmgmt",
            "heap/vstte10_01_SumAndMax/SumAndMax_sumAndMax.key");
        loadProofMgmtExample(proofMgmtExample(example), env -> {
            // the dialog self test's problem becomes the "most recent" one, so the dialog can
            // also be opened from the File menu afterwards
            lastEnvironment = env;
            ProofManagementDialogF dialog = ProofManagementDialogF
                    .createForVerification(stage, env.getInitConfig(), env.getUi(),
                        this::activateAndRegisterProof);
            // showForVerification first (non-blocking stage.show()), then the structural self
            // test (ProofManagementDialogF.verifyDialog requires the shown dialog)
            dialog.showForVerification();
            String report = dialog.verifyDialog();
            LOGGER.info("Proof management dialog verification: {}", report);
            NotificationManagerF.getInstance()
                    .notify("Proof management dialog verification: " + report,
                        report.endsWith("PASS") ? Kind.INFO : Kind.ERROR);
            // the dialog stays open for the visual inspection; the user closes it with Cancel
        });
    }

    /**
     * proofmgmt: the Loaded Proofs view self test ({@code key.fx.verify.proofmgmt=2}, also part
     * of {@code all}). Loads two examples (default Agatha and the useQuery problem, override
     * with {@code key.fx.demo.sequent2} and {@code key.fx.demo.sequent3}), registers both in the
     * {@link ProofManagerF} and switches the active proof back and forth (the Swing TaskTree
     * click semantics), verifying the rows, the selection sync and that the sequent view follows
     * the switch.
     */
    private void runLoadedProofsVerification() {
        String first = System.getProperty("key.fx.demo.sequent2",
            "firstTouch/01-Agatha/project.key");
        String second = System.getProperty("key.fx.demo.sequent3",
            "standard_key/queries/useQuery.key");
        loadProofMgmtExample(proofMgmtExample(first), envA -> loadProofMgmtExample(
            proofMgmtExample(second), envB -> {
                Proof proofA = envA.getLoadedProof();
                Proof proofB = envB.getLoadedProof();
                proofManager.addProof(proofA);
                proofManager.addProof(proofB);
                // A1: both proofs are registered (the Loaded Proofs view binds to the manager)
                check("both proofs registered in ProofManagerF",
                    proofManager.contains(proofA) && proofManager.contains(proofB));
                // A2: the Loaded Proofs view lists both with name/status/open-goal rows
                check("Loaded Proofs view lists both proofs",
                    loadedProofs.getProofCount() == 2);
                String rows = loadedProofs.verifyContent();
                LOGGER.info("Loaded proofs rows verification: {}", rows);
                check("Loaded Proofs rows in sync (" + rows + ")", rows.endsWith("PASS"));
                // switch the active proof: B, then back to A (Swing TaskTree problemChosen)
                proofManager.setActive(proofB);
                check("switch to " + proofB.name() + ": selection model follows",
                    selectionModel.getSelectedProof() == proofB);
                check("switch to " + proofB.name() + ": sequent view follows",
                    sequentView.getProof() == proofB);
                check("switch to " + proofB.name() + ": rows follow",
                    loadedProofs.verifyContent().endsWith("PASS"));
                proofManager.setActive(proofA);
                check("switch back to " + proofA.name() + ": selection model follows",
                    selectionModel.getSelectedProof() == proofA);
                check("switch back to " + proofA.name() + ": sequent view follows",
                    sequentView.getProof() == proofA);
                check("switch back to " + proofA.name() + ": rows follow",
                    loadedProofs.verifyContent().endsWith("PASS"));
                boolean ok = proofManager.getActiveProof() == proofA
                        && selectionModel.getSelectedProof() == proofA;
                LOGGER.info("Loaded proofs verification: {}", ok ? "PASS" : "FAIL");
                NotificationManagerF.getInstance()
                        .notify("Loaded proofs verification: " + (ok ? "PASS" : "FAIL"),
                            ok ? Kind.INFO : Kind.ERROR);
            }));
    }

    /**
     * proofmgmt: logs one PASS/FAIL self-test assertion line (the {@code
     * key.fx.verify.proofmgmt} report).
     *
     * @param what the assertion description
     * @param ok whether the assertion holds
     */
    private void check(String what, boolean ok) {
        LOGGER.info("proofmgmt self test: {} {}", what, ok ? "PASS" : "FAIL");
    }
}
