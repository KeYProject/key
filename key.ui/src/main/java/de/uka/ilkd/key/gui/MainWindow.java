/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.awt.*;
import java.awt.event.ActionEvent;
import java.awt.event.KeyEvent;
import java.awt.event.KeyListener;
import java.awt.event.MouseEvent;
import java.beans.PropertyChangeEvent;
import java.beans.PropertyChangeListener;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.file.Path;
import java.util.*;
import java.util.List;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.prefs.BackingStoreException;
import java.util.prefs.Preferences;
import java.util.stream.Stream;
import javax.swing.*;
import javax.swing.border.TitledBorder;
import javax.swing.event.ChangeListener;
import javax.swing.event.MenuEvent;
import javax.swing.event.MenuListener;
import javax.swing.event.MouseInputAdapter;

import de.uka.ilkd.key.control.AutoModeListener;
import de.uka.ilkd.key.control.TermLabelVisibilityManager;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.core.KeYSelectionEvent;
import de.uka.ilkd.key.core.KeYSelectionListener;
import de.uka.ilkd.key.gui.actions.*;
import de.uka.ilkd.key.gui.actions.useractions.ProofLoadUserAction;
import de.uka.ilkd.key.gui.configuration.Config;
import de.uka.ilkd.key.gui.docking.DockingHelper;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension;
import de.uka.ilkd.key.gui.extension.api.TabPanel;
import de.uka.ilkd.key.gui.extension.impl.KeYGuiExtensionFacade;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.gui.help.HelpFacade;
import de.uka.ilkd.key.gui.help.HelpInfo;
import de.uka.ilkd.key.gui.nodeviews.*;
import de.uka.ilkd.key.gui.notification.NotificationManager;
import de.uka.ilkd.key.gui.notification.events.ExitKeYEvent;
import de.uka.ilkd.key.gui.notification.events.NotificationEvent;
import de.uka.ilkd.key.gui.plugins.action_history.ActionHistoryExtension;
import de.uka.ilkd.key.gui.proofdiff.ProofDiffFrame;
import de.uka.ilkd.key.gui.prooftree.ProofTreeView;
import de.uka.ilkd.key.gui.settings.FontSizeFacade;
import de.uka.ilkd.key.gui.settings.SettingsManager;
import de.uka.ilkd.key.gui.smt.DropdownSelectionButton;
import de.uka.ilkd.key.gui.sourceview.SourceViewFrame;
import de.uka.ilkd.key.gui.utilities.LruCached;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.macros.DefaultAutoMacro;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.io.ProblemLoader;
import de.uka.ilkd.key.settings.*;
import de.uka.ilkd.key.smt.SolverTypeCollection;
import de.uka.ilkd.key.smt.solvertypes.SolverType;
import de.uka.ilkd.key.ui.AbstractMediatorUserInterfaceControl;
import de.uka.ilkd.key.util.KeYConstants;
import de.uka.ilkd.key.util.KeYResourceManager;
import de.uka.ilkd.key.util.PreferenceSaver;
import de.uka.ilkd.key.util.ThreadUtilities;

import org.key_project.logic.Name;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.Sequent;

import bibliothek.gui.dock.StackDockStation;
import bibliothek.gui.dock.common.CControl;
import bibliothek.gui.dock.common.SingleCDockable;
import bibliothek.gui.dock.common.intern.CDockable;
import bibliothek.gui.dock.station.stack.tab.layouting.TabPlacement;
import com.formdev.flatlaf.FlatLightLaf;
import com.formdev.flatlaf.util.SystemInfo;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.settings.FeatureSettings.createFeature;

@HelpInfo()
@NullMarked
public final class MainWindow extends JFrame {

    /**
     * size of the tool bar icons
     */
    public static final int TOOLBAR_ICON_SIZE = 16;
    /**
     * size of the tab icons
     */
    public static final float TAB_ICON_SIZE = 16f;
    /**
     * Tooltip for auto mode button.
     */
    public static final String AUTO_MODE_TEXT = "Start/stop automated proof search";

    private static final String PARA =
        "<p style=\"font-family: lucida;font-size: 12pt;font-weight: bold\">";

    private static final Logger LOGGER = LoggerFactory.getLogger(MainWindow.class);
    private static final FeatureSettings.Feature FEATURE_BULK_UI_TEST = createFeature(
        "BULK_UI_TEST",
        "Activates the 'Run All Proofs' action that allows you to run multiple proofs inside the UI.",
        false);

    private static @Nullable MainWindow instance = null;
    /**
     * Search bar for Sequent Views.
     */
    private final SequentViewSearchBar sequentViewSearchBar;
    /**
     * SequentView for the current goal
     */
    private final CurrentGoalView currentGoalView;

    private final GoalList openGoalsView;
    private final ProofTreeView proofTreeView;
    private final InfoView infoView;
    private final StrategySelectionView strategySelectionView;
    /**
     * JScrollPane for displaying SequentViews
     */
    private final MainFrame mainFrame;
    /**
     * the view to show source code and symbolic execution information
     */
    private final SourceViewFrame sourceViewFrame;
    /**
     * Use this SequentView in case no proof is loaded.
     */
    private final EmptySequent emptySequent;
    /**
     * contains a list of all proofs
     */
    private final JScrollPane proofListView;
    private final TaskTree proofList;
    /**
     * the mediator is stored here
     */
    private final KeYMediator mediator;
    /**
     * the user interface which direct all notifications to this window
     */
    private final WindowUserInterfaceControl userInterface;
    /**
     * listener to global proof events
     */
    private final MainProofListener proofListener;

    private final RecentFileMenu recentFileMenu;
    /**
     * action for starting and stopping automatic mode
     */
    private final AutoModeAction autoModeAction;
    private final NotificationManager notificationManager;
    private final PreferenceSaver prefSaver =
        new PreferenceSaver(Preferences.userNodeForPackage(MainWindow.class));
    /**
     * The constructor receives {@code this} before construction completes (EISOP initialization
     * check); the action only observes the window after construction, suppressed with a scoped
     * key.
     */
    @SuppressWarnings({ "nullness:argument.type.incompatible",
        "nullness:assignment.type.incompatible" })
    private final HidePackagePrefixToggleAction hidePackagePrefixToggleAction =
        new HidePackagePrefixToggleAction(this);
    /**
     * The constructor receives {@code this} before construction completes (EISOP initialization
     * check); the action only observes the window after construction, suppressed with a scoped
     * key.
     */
    @SuppressWarnings({ "nullness:argument.type.incompatible",
        "nullness:assignment.type.incompatible" })
    private final ToggleSequentViewTooltipAction toggleSequentViewTooltipAction =
        new ToggleSequentViewTooltipAction(this);
    /** See {@link #toggleSequentViewTooltipAction}; suppressed with a scoped key. */
    @SuppressWarnings({ "nullness:argument.type.incompatible",
        "nullness:assignment.type.incompatible" })
    private final ToggleSourceViewTooltipAction toggleSourceViewTooltipAction =
        new ToggleSourceViewTooltipAction(this);
    /** See {@link #toggleSequentViewTooltipAction}; suppressed with a scoped key. */
    @SuppressWarnings({ "nullness:argument.type.incompatible",
        "nullness:assignment.type.incompatible" })
    private final ToggleProofTreeTooltipAction toogleProofTreeTooltipAction =
        new ToggleProofTreeTooltipAction(this);
    private final TermLabelMenu termLabelMenu;
    private boolean frozen = false;
    /**
     *
     */
    /**
     * The constructor receives {@code this} before construction completes (EISOP initialization
     * check); the control only manages the window's dock layout after construction, suppressed
     * with a scoped key.
     */
    @SuppressWarnings({ "nullness:argument.type.incompatible",
        "nullness:assignment.type.incompatible" })
    private final CControl dockControl = new CControl(this);
    /**
     * the first toolbar
     */
    private JToolBar controlToolBar;
    /**
     * the second toolbar
     */
    private JToolBar fileOpToolBar;
    /**
     * the status line
     */
    private MainStatusLine statusLine;
    /**
     * action for opening a KeY file
     */
    private OpenFileAction openFileAction;

    private OpenSingleJavaFileAction openSingleJavaFileAction;

    /**
     * action for opening an example
     */
    private OpenExampleAction openExampleAction;
    /**
     * action for opening the most recent KeY file
     */
    private @Nullable OpenMostRecentFileAction openMostRecentFileAction;
    /**
     * action for editing the most recent KeY file
     */
    private EditMostRecentFileAction editMostRecentFileAction;
    /**
     * action for saving a proof (attempt)
     */
    private SaveFileAction saveFileAction;
    /**
     * action for saving a proof as a bundle
     */
    private SaveBundleAction saveBundleAction;
    private QuickSaveAction quickSaveAction;
    private QuickLoadAction quickLoadAction;
    /**
     * action for opening the proof management dialog
     */
    private ProofManagementAction proofManagementAction;
    /**
     * action for loading taclets onto a ongoing proof
     */
    private LemmaGenerationAction loadUserDefinedTacletsAction;
    private LemmaGenerationAction loadUserDefinedTacletsForProvingAction;
    private LemmaGenerationAction loadKeYTaclets;
    private LemmaGenerationBatchModeAction lemmaGenerationBatchModeAction;

    /**
     * actions for changing the selection on the proof tree
     */
    private GoalSelectAboveAction goalSelectAboveAction;
    private GoalSelectBelowAction goalSelectBelowAction;
    private DropdownSelectionButton smtComponent;
    private DropdownSelectionButton.EmptyAction noSolverSelected;
    private @Nullable ChangeListener selectAllListener;
    private JCheckBoxMenuItem selectAll;
    private JSeparator separator;
    private DropdownSelectionButton automationComponent;
    private ExitMainAction exitMainAction;
    private ShowActiveSettingsAction showActiveSettingsAction;
    private UnicodeToggleAction unicodeToggleAction;
    private SelectionBackAction selectionBackAction;
    private SelectionForwardAction selectionForwardAction;

    private SingleCDockable dockProofListView;
    private SingleCDockable dockSourceView;
    private SingleCDockable dockSequent;

    /*
     * A function collapsing multiple SMTInvokeActions into one that starts a union of all solver
     * types contained in any of the input actions. None-SMTInvokeActions in the input are ignored.
     */
    /**
     * The lambda receives and returns {@code this} and reads the (not yet assigned)
     * {@link #noSolverSelected} field while the receiver is under initialization (EISOP
     * initialization check); the function only executes at UI runtime when the window is fully
     * constructed, suppressed with scoped keys.
     */
    @SuppressWarnings({ "nullness:argument.type.incompatible",
        "nullness:return.type.incompatible" })
    private final Function<Action[], @Nullable Action> collapseChoice = a -> {
        Set<SolverType> types = new HashSet<>();
        StringBuilder builder = new StringBuilder();
        for (Action action : a) {
            // Ignore all none-SMTInvokeActions
            if (action instanceof SMTInvokeAction) {
                types.addAll(((SMTInvokeAction) action).getSolverUnion().getTypes());
            }
        }
        if (types.isEmpty() || a.length == 0) {
            return noSolverSelected;
        }
        for (SolverType type : types) {
            builder.append(type.getName()).append(", ");
        }
        builder.delete(builder.length() - 2, builder.length());
        SolverTypeCollection chosenSolvers =
            new SolverTypeCollection(builder.toString(), types.size(), types);
        return new SMTInvokeAction(chosenSolvers, this);
    };

    /**
     * set to true if the view of the current goal should not be updated
     */
    private boolean disableCurrentGoalView = false;

    private final LruCached<HTMLSyntaxHighlighter.Args, String> highlightCache =
        new LruCached<>(HTMLSyntaxHighlighter.Args::run);

    /**
     * List of automation actions for the dropdown button.
     * To add new automation modes, add them to {@link #createAutomationActions()}.
     */
    private final List<Action> automationActions;

    /*
     * This class should only be instantiated once!
     *
     * The window configuration below operates on {@code this} while it is still under
     * initialization (EISOP initialization check): {@code this}-passing constructors, listener
     * registrations and UI-building helper calls. The helper methods ({@code layoutMain()},
     * {@code createActions()} and friends) assign the remaining window fields before any of them
     * is used, so all accesses are safe once the constructor returns, suppressed with scoped
     * keys.
     */
    @SuppressWarnings({ "nullness:method.invocation.invalid",
        "nullness:argument.type.incompatible", "nullness:assignment.type.incompatible",
        "nullness:initialization.fields.uninitialized", "nullness:dereference.of.nullable",
        "NullAway" })
    private MainWindow() {
        InputMap inputMap =
            getRootPane().getInputMap(JComponent.WHEN_ANCESTOR_OF_FOCUSED_COMPONENT);
        inputMap.put(HelpFacade.ACTION_OPEN_HELP.getAcceleratorKey(), HelpFacade.ACTION_OPEN_HELP);
        getRootPane().getActionMap().put(HelpFacade.ACTION_OPEN_HELP, HelpFacade.ACTION_OPEN_HELP);

        setTitle(KeYResourceManager.getManager().getUserInterfaceTitle());
        setLocationByPlatform(true);
        applyGnomeWorkaround();
        if (!applyTaskbarIcon()) {
            applyMacOsWorkaround();
        }
        setIconImages(IconFactory.applicationLogos());

        setDefaultCloseOperation(DO_NOTHING_ON_CLOSE);
        proofListener = new MainProofListener();
        userInterface = new WindowUserInterfaceControl(this);
        mediator = getMainWindowMediator(userInterface);
        KeYGuiExtensionFacade.getStartupExtensions().forEach(it -> it.preInit(this, mediator));

        Config.DEFAULT.setDefaultFonts();
        ViewSettings vs = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        FontSizeFacade.resizeFonts(vs.getUIFontSizeFactor());

        termLabelMenu = new TermLabelMenu(this);
        currentGoalView = new CurrentGoalView(this);
        emptySequent = new EmptySequent(this);
        sequentViewSearchBar = new SequentViewSearchBar(emptySequent);
        autoModeAction = new AutoModeAction(this);
        mainFrame = new MainFrame(this, emptySequent);
        sourceViewFrame = new SourceViewFrame(this);
        proofList = new TaskTree(mediator);
        proofListView = new JScrollPane(proofList);

        notificationManager = new NotificationManager(mediator, this);
        recentFileMenu = new RecentFileMenu(this);
        recentFileMenu.loadEntries();

        proofTreeView = new ProofTreeView(mediator);
        infoView = new InfoView(mediator);
        strategySelectionView = new StrategySelectionView(this, mediator);
        openGoalsView = new GoalList(mediator);

        // Initialize automation actions
        automationActions = createAutomationActions();

        // Register keyboard shortcut for default automation action (Ctrl+Space)
        if (!automationActions.isEmpty()) {
            Action defaultAction = automationActions.get(0);
            KeyStroke accelerator = (KeyStroke) defaultAction.getValue(Action.ACCELERATOR_KEY);
            if (accelerator != null) {
                inputMap.put(accelerator, "defaultAutomation");
                getRootPane().getActionMap().put("defaultAutomation", defaultAction);
            }
        }

        layoutMain();
        SwingUtilities.updateComponentTreeUI(this);
        ToolTipManager.sharedInstance().setDismissDelay(30000);
        addWindowListener(exitMainAction.windowListener);
        exitMainAction.installQuitHandler();
        MacroKeyBinding.registerMacroKeyBindings(mediator, currentGoalView, getRootPane());

        KeYGuiExtensionFacade.installKeyboardShortcuts(mediator, (JComponent) getContentPane(),
            KeYGuiExtension.KeyboardShortcuts.MAIN_WINDOW);

        KeYGuiExtensionFacade.getStartupExtensions().forEach(it -> it.init(this, mediator));

        DockingHelper.focus(this, ProofTreeView.class);
    }

    public LruCached<HTMLSyntaxHighlighter.Args, String> getHighlightCache() {
        return highlightCache;
    }

    /**
     *
     */
    private boolean applyTaskbarIcon() {
        // https://stackoverflow.com/questions/50403677/changing-the-default-java-coffee-dock-icon-to-something-else
        try {
            Image image = IconFactory.keyLogo();
            Class<?> appClass = Class.forName("java.awt.Taskbar");
            Method getTaskbar = appClass.getMethod("getTaskbar");
            Method setIconImage = appClass.getMethod("setIconImage", Image.class);
            Object taskbar = invokeStatic(getTaskbar); // static method
            if (taskbar == null) {
                // the reflective call failed to produce a taskbar object; treat it like the
                // exception path (the previous code crashed with an NPE here)
                return false;
            }
            setIconImage.invoke(taskbar, image);
            return true;
        } catch (ClassNotFoundException | NoSuchMethodException | IllegalAccessException
                | InvocationTargetException e) {
            return false;
        }
    }

    /**
     * Invokes a static method reflectively. The receiver object is irrelevant for a static method,
     * but {@code Method.invoke} still takes one as a parameter; passing {@code null} is
     * runtime-legal here although the annotated JDK declares the parameter non-null, suppressed
     * with a scoped key.
     */
    @SuppressWarnings("nullness:argument.type.incompatible")
    private static @Nullable Object invokeStatic(Method method) throws InvocationTargetException,
            IllegalAccessException {
        return method.invoke(null);
    }

    /**
     * Set the dock image on MacOS <=10.6.
     */
    private boolean applyMacOsWorkaround() {
        // https://stackoverflow.com/questions/50403677/changing-the-default-java-coffee-dock-icon-to-something-else
        try {
            Class<?> appClass = Class.forName("com.apple.eawt.Application");
            Class<?>[] params = new Class<?>[] { Image.class };
            Method getApplication = appClass.getMethod("getApplication");
            Object application = getApplication.invoke(appClass);
            if (application == null) {
                // the reflective call failed to produce an application object; treat it like the
                // exception path (the previous code crashed with an NPE here)
                return false;
            }
            Method setDockIconImage = appClass.getMethod("setDockIconImage", params);
            setDockIconImage.invoke(application, IconFactory.keyLogo());
            return true;
        } catch (NoSuchMethodException | SecurityException | IllegalAccessException
                | IllegalArgumentException | InvocationTargetException
                | ClassNotFoundException ignored) {
            return false;
        }
    }

    public static MainWindow getInstance() {
        return getInstance(true);
    }

    public static MainWindow getInstance(boolean ensureIsVisible) {
        if (GraphicsEnvironment.isHeadless()) {
            LOGGER.error(
                "Error: KeY started in graphical mode, but no graphical environment present or supported.");
            LOGGER.error(
                "If this is unexpected, ensure that you are not using a headless version of Java " +
                    "(or force windowed mode with java parameter -Djava.awt.headless=false).");
            LOGGER.error("Otherwise, please use the --auto option to start KeY in batch mode.");
            LOGGER.error("Use the --help option for more command line options.");
            System.exit(-1);
        }
        // always construct MainWindow on event dispatch thread
        if (!EventQueue.isDispatchThread()) {
            try {
                SwingUtilities.invokeAndWait(MainWindow::getInstance);
            } catch (InterruptedException | InvocationTargetException e) {
                throw new RuntimeException(e);
            }
            MainWindow constructed = instance;
            if (constructed == null) {
                // the dispatch-thread construction always assigns {@code instance} before the
                // delegate returns; a {@code null} here is an impossible state in which the
                // previous code returned {@code null} to a non-null caller
                throw new NullPointerException(
                    "MainWindow not initialized on the dispatch thread.");
            }
            return constructed;
        }

        MainWindow result = instance;
        if (result == null) {
            updateLookAndFeel();
            result = new MainWindow();
            instance = result;
            final var viewSettings = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
            final PropertyChangeListener propertyChangeListener = (evt) -> updateLookAndFeel();
            viewSettings.addPropertyChangeListener(
                ViewSettings.PROP_DEFAULT_LOOK_AND_FEEL_DECORATED, propertyChangeListener);
            viewSettings.addPropertyChangeListener(
                ViewSettings.PROP_LOOK_AND_FEEL, propertyChangeListener);

            if (ensureIsVisible) {
                result.setVisible(true);
            }
        }
        return result;
    }

    private static void updateLookAndFeel() {
        final var viewSettings = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        String laf = viewSettings.getLookAndFeel();
        try {
            UIManager.setLookAndFeel(laf);
        } catch (ClassNotFoundException | InstantiationException | IllegalAccessException
                | UnsupportedLookAndFeelException e) {
            FlatLightLaf.setup();
        }

        if (SystemInfo.isLinux) {
            // enable custom window decorations
            JFrame.setDefaultLookAndFeelDecorated(viewSettings.isDefaultLookAndFeelDecorated());
            JDialog.setDefaultLookAndFeelDecorated(viewSettings.isDefaultLookAndFeelDecorated());
        }

        for (Window w : Window.getWindows()) {
            SwingUtilities.updateComponentTreeUI(w);
        }
    }

    /**
     * <p>
     * Checks if an instance of the main window is already created or not.
     * </p>
     * <p>
     * <b>This method is required, because the Eclipse integration of KeY has to do some cleanup
     * only if a {@link MainWindow} instance exists.</b>
     * </p>
     *
     * @return {@code true} {@link MainWindow} exists and is available via {@link #getInstance()},
     *         {@code false} {@link MainWindow} is not instantiated and will be instantiated via
     *         {@link #getInstance()}.
     */
    public static boolean hasInstance() {
        return instance != null;
    }

    public TermLabelVisibilityManager getVisibleTermLabels() {
        return termLabelMenu.getVisibleTermLabels();
    }

    /**
     * Workaround to an issue with the Gnome window manager. This sets the application title in the
     * app menu (in the top bar) to "KeY" instead of the full class name ("de-uka-ilkd...."). This
     * should not have a negative effect on other window managers. See
     * <a href="http://elliotth.blogspot.de/2007/02/fixing-wmclass-for-your-java.html"> here</a> for
     * details.
     */
    private void applyGnomeWorkaround() {
        Toolkit xToolkit = Toolkit.getDefaultToolkit();
        Field awtAppClassNameField;
        try {
            awtAppClassNameField = xToolkit.getClass().getDeclaredField("awtAppClassName");
            awtAppClassNameField.setAccessible(true);
            awtAppClassNameField.set(xToolkit, "KeY");
        } catch (Exception ignored) {
        }
    }

    /**
     * Returns the MainWindow KeyMediator.
     *
     * @param userInterface The UserInterfaceControl.
     */
    private KeYMediator getMainWindowMediator(AbstractMediatorUserInterfaceControl userInterface) {
        KeYMediator result = new KeYMediator(userInterface);
        // Not sure if this is needed.
        // Automode stopped is always fired next and sets it as well (does not cause a duplicate
        // listener).
        result.addKeYSelectionListener(proofListener);
        // This method delegates the request only to the UserInterfaceControl which implements the
        // functionality.
        // No functionality is allowed in this method body!
        result.getUI().getProofControl().addAutoModeListener(proofListener);
        result.addGUIListener(new MainGUIListener());
        return result;
    }

    public CControl getDockControl() {
        return dockControl;
    }

    /**
     * return the mediator
     *
     * @return the mediator
     */
    public KeYMediator getMediator() {
        if (mediator == null) {
            throw new NullPointerException("KeYMediator is not set.");
        }
        return mediator;
    }

    /**
     * initialised, creates GUI and lays out the main frame
     */
    private void layoutMain() {
        // set overall layout manager
        getContentPane().setLayout(new BorderLayout());

        // default size
        setPreferredSize(new Dimension(1000, 750));

        // FIXME do this NOT in layout of GUI
        // minimize interaction
        final boolean stupidMode =
            ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().getTacletFilter();
        userInterface.getProofControl().setMinimizeInteraction(stupidMode);

        // set up actions
        openFileAction = new OpenFileAction(this);
        openSingleJavaFileAction = new OpenSingleJavaFileAction(this);
        openExampleAction = new OpenExampleAction(this);
        openMostRecentFileAction = new OpenMostRecentFileAction(this);
        editMostRecentFileAction = new EditMostRecentFileAction(this);
        saveFileAction = new SaveFileAction(this);
        saveBundleAction = new SaveBundleAction(this);
        quickSaveAction = new QuickSaveAction(this);
        quickLoadAction = new QuickLoadAction(this);
        proofManagementAction = new ProofManagementAction(this);
        exitMainAction = new ExitMainAction(this);
        showActiveSettingsAction = new ShowActiveSettingsAction(this);
        loadUserDefinedTacletsAction = new LemmaGenerationAction.ProveAndAddTaclets(this);
        loadUserDefinedTacletsForProvingAction =
            new LemmaGenerationAction.ProveUserDefinedTaclets(this);
        loadKeYTaclets = new LemmaGenerationAction.ProveKeYTaclets(this);
        lemmaGenerationBatchModeAction = new LemmaGenerationBatchModeAction(this);
        unicodeToggleAction = new UnicodeToggleAction(this);
        goalSelectAboveAction = new GoalSelectAboveAction(this);
        goalSelectBelowAction = new GoalSelectBelowAction(this);
        SelectionHistory history = new SelectionHistory(mediator);
        selectionBackAction = new SelectionBackAction(this, history);
        selectionForwardAction = new SelectionForwardAction(this, history);
        history.addChangeListener(selectionBackAction);
        history.addChangeListener(selectionForwardAction);
        selectionBackAction.update();
        selectionForwardAction.update();

        // create menubar
        JMenuBar bar = createMenuBar();
        setJMenuBar(bar);

        // create tool bars
        controlToolBar = createProofControlToolBar();
        fileOpToolBar = createFileOpsToolBar();

        JPanel toolBarPanel = new JPanel();
        toolBarPanel.setLayout(new FlowLayout(FlowLayout.LEADING));
        toolBarPanel.add(controlToolBar);
        toolBarPanel.add(fileOpToolBar);
        toolBarPanel.add(createNavigationToolBar());

        KeYGuiExtensionFacade.createToolbars(this).forEach(toolBarPanel::add);

        getContentPane().add(toolBarPanel, BorderLayout.PAGE_START);

        proofListView.setPreferredSize(new Dimension(350, 100));
        proofListView.setBorder(new TitledBorder("Proofs"));

        mainFrame.add(sequentViewSearchBar, BorderLayout.SOUTH);

        dockControl.putProperty(StackDockStation.TAB_PLACEMENT, TabPlacement.TOP_OF_DOCKABLE);

        getContentPane().add(dockControl.getContentArea());

        dockProofListView = DockingHelper.createSingleDock("Loaded Proofs", proofListView,
            TaskTree.class.getName());
        dockSequent = DockingHelper.createSingleDock("Sequent", mainFrame);
        dockSourceView = DockingHelper.createSingleDock("Source", sourceViewFrame);

        Stream<TabPanel> extensionPanels = KeYGuiExtensionFacade.getAllPanels(this);
        Stream<TabPanel> defaultPanels =
            Stream.of(proofTreeView, infoView, strategySelectionView, openGoalsView);
        Stream.concat(defaultPanels, extensionPanels).map(DockingHelper::createSingleDock)
                .forEach(dockControl::addDockable);
        dockControl.addDockable(dockProofListView);
        dockControl.addDockable(dockSequent);
        dockControl.addDockable(dockSourceView);

        dockProofListView.setVisible(true);
        dockSequent.setVisible(true);

        dockSourceView.setVisible(true);

        KeYGuiExtensionFacade.getAllPanels(this)
                .forEach(it -> DockingHelper.addLeftPanel(it.getClass().getName()));
        DockingHelper.restoreFactoryDefault(this);

        Font windowFont = getFont();
        if (windowFont == null) {
            // the look and feel always assigns a font; fall back to a default dialog font for
            // the impossible unassigned case
            windowFont = new Font(Font.DIALOG, Font.PLAIN, 12);
        }
        statusLine = new MainStatusLine("<html>" + PARA + KeYConstants.COPYRIGHT + PARA
            + "KeY is free software and comes with ABSOLUTELY NO WARRANTY."
            + " See About | License.", windowFont);
        getContentPane().add(statusLine, BorderLayout.SOUTH);

        // load preferred sizes from system preferences
        setName("mainWindow");

        // bugfix: If this is not here, KeY starts with a 0x0 window if invoked
        // for the first time.
        setSize(1000, 600);

        loadPreferences(this);
    }

    private JToolBar createFileOpsToolBar() {
        JToolBar fileOperations = new JToolBar("File Operations");
        fileOperations.setFloatable(false);
        fileOperations.add(openFileAction);
        // the most-recent-file action may be absent (no preference available yet)
        if (openMostRecentFileAction != null) {
            fileOperations.add(openMostRecentFileAction);
        }
        fileOperations.add(editMostRecentFileAction);
        fileOperations.add(saveFileAction);
        fileOperations.add(saveBundleAction);
        fileOperations.addSeparator();
        fileOperations.add(proofManagementAction);

        return fileOperations;
    }

    private JToolBar createProofControlToolBar() {
        JToolBar toolBar = new JToolBar("Proof Control");
        toolBar.setFloatable(false);
        toolBar.setRollover(true);

        DropdownSelectionButton autoComp = createAutomationComponent();
        toolBar.add(autoComp.getActionComponent());
        toolBar.add(autoComp.getSelectionComponent());
        toolBar.addSeparator();
        toolBar.addSeparator();
        toolBar.addSeparator();
        DropdownSelectionButton comp = createSMTComponent();
        toolBar.add(comp.getActionComponent());
        toolBar.add(comp.getSelectionComponent());
        toolBar.addSeparator();
        toolBar.add(new GoalBackAction(this, false));
        toolBar.add(new PruneProofAction(this));
        var act = new ActionHistoryExtension(this, mediator);
        toolBar.add(act.getUndoButton().getAction());
        toolBar.add(act.getUndoUptoButton());
        toolBar.addSeparator();

        return toolBar;
    }

    private JToolBar createNavigationToolBar() {
        JToolBar toolBar = new JToolBar("Selection Navigation");
        toolBar.setFloatable(false);
        toolBar.setRollover(true);

        SelectionHistory history = new SelectionHistory(mediator);
        toolBar.add(selectionBackAction);
        toolBar.add(selectionForwardAction);
        toolBar.addSeparator();

        return toolBar;
    }

    /**
     * Create the {@link #smtComponent} for selecting SMT solvers.
     *
     * @return the {@link #smtComponent}
     */
    private DropdownSelectionButton createSMTComponent() {
        smtComponent = new DropdownSelectionButton(TOOLBAR_ICON_SIZE);
        noSolverSelected = new DropdownSelectionButton.EmptyAction(true);
        noSolverSelected.setText("SMT");
        noSolverSelected.setToolTip("Choose at least one SMT solver to run");
        // Configure the smtComponent's empty item (this is selected if no solvers are available):
        String noneAvailableText = "No solver available";
        String noneAvailableTip = "<html>No SMT solver is applicable for KeY.<br>"
            + "<br>If a solver is installed on your system,"
            + "<br>please configure the KeY-System accordingly:" + System.lineSeparator()
            + "<br>Options | SMT Solvers</html>";
        smtComponent.setEmptyItem(noneAvailableText, noneAvailableTip);

        // Prepend "Run" to the currently selected action in the smtComponent
        smtComponent.setPrefix("Run ");

        /*
         * Add a ChangeListener to the smtComponent that sets the active solver union of the
         * settings to the currently selected one (if the selected action is an SMTInvokeAction).
         */
        smtComponent.addListener(e -> {
            DropdownSelectionButton but = (DropdownSelectionButton) e.getSource();
            if (but.getAction() instanceof SMTInvokeAction action) {
                ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings()
                        .setActiveSolverUnion(action.getSolverUnion());
            }
        });

        /*
         * Add a ChangeListener to the smtComponent that checks whether currently no solvers are
         * selected, but solvers are available (<-> noSolverSelected is the selected action, see
         * collapseChoice for that).
         */
        smtComponent.addListener(c -> {
            if (smtComponent.getAction() == noSolverSelected) {
                // Make sure the tooltip and text are shown.
                noSolverSelected.putValue(Action.NAME, noSolverSelected.toString());
                String toolTip = noSolverSelected.getToolTip();
                if (toolTip != null) {
                    noSolverSelected.putValue(Action.SHORT_DESCRIPTION, toolTip);
                }
                boolean selectionEnabled = smtComponent.getSelectionComponent().isEnabled();
                // Disable the action button.
                smtComponent.setEnabled(false);
                // Disabling the action button also disables the selection button,
                // so enable that again (if it was before).
                smtComponent.getSelectionComponent().setEnabled(selectionEnabled);
            }
        });

        // The selectAll button of the dropdown menu, this can be reused instead of creating
        // it anew every time.
        selectAll = new JCheckBoxMenuItem("Select All");
        selectAll.setFocusPainted(false);
        selectAll.setEnabled(true);
        separator = new JSeparator();

        // Update the smtComponent with the currently (on start) available SMT solvers.
        updateSMTSelectMenu();
        mediator.addKeYSelectionListener(new DPEnableControl());
        return smtComponent;
    }

    // @formatter:off
    /**
     * Creates the list of automation actions for the dropdown button.
     * <p>
     * The first action in the list is the default and will be triggered by the {@code Ctrl+Space}
     * keyboard shortcut. Actions are displayed in the dropdown menu in the order they are added.
     * </p>
     * <p>
     * To add new automation modes, simply add them to this list. No configuration file or service
     * loader is needed. For macro-based automations, use {@link MacroAutomationAction}. For custom
     * behaviors, extend {@link MainWindowAction}.
     * </p>
     * <p>
     * Example:
     *
     * <pre>
     * {@code
     * actions.add(new MacroAutomationAction(this,
     *     new YourCustomMacro(),
     *     "Your Automation Name",
     *     IconFactory.yourIcon(TOOLBAR_ICON_SIZE)));
     * }
     * </pre>
     * </p>
     *
     * @return list of automation actions
     * @see MacroAutomationAction
     * @see AutoModeAction
     */
    // @formatter:on
    private List<Action> createAutomationActions() {
        return List.of(
            new MacroAutomationAction(this,
                new DefaultAutoMacro(),
                IconFactory.automationWithOverlay(TOOLBAR_ICON_SIZE, "A")),
            new MacroAutomationAction(this,
                new de.uka.ilkd.key.macros.FullAutoPilotProofMacro(),
                IconFactory.automationWithOverlay(TOOLBAR_ICON_SIZE, "S")),
            new MacroAutomationAction(this,
                new de.uka.ilkd.key.macros.AutoPilotPrepareProofMacro(),
                IconFactory.automationWithOverlay(TOOLBAR_ICON_SIZE, "P")),
            new MacroAutomationAction(this,
                new de.uka.ilkd.key.macros.ScriptAwareMacro(),
                IconFactory.automationWithOverlay(TOOLBAR_ICON_SIZE, "J")));
    }

    /**
     * Create the automation component dropdown button.
     * This replaces the old auto mode button with a configurable dropdown selector.
     *
     * @return the automation {@link DropdownSelectionButton}
     */
    private DropdownSelectionButton createAutomationComponent() {
        automationComponent = new DropdownSelectionButton(TOOLBAR_ICON_SIZE);

        // Convert list to array
        Action[] actionArray = automationActions.toArray(new Action[0]);

        // Identity reducer - just return the single selected action
        Function<Action[], @Nullable Action> identityReducer = a -> {
            if (a.length == 0) {
                return null;
            }
            return a[0];
        };

        // Set items with single selection (maxChoiceAmount = 1)
        automationComponent.setItems(actionArray, identityReducer, 1);

        // Add change listener to update enabled state based on proof status
        automationComponent.addListener(e -> {
            Proof proof = mediator.getSelectedProof();
            boolean hasProof = proof != null && !proof.closed();
            automationComponent.setEnabled(hasProof);
        });

        // Initialize enabled state
        Proof initialProof = mediator.getSelectedProof();
        automationComponent.setEnabled(initialProof != null && !initialProof.closed());

        automationComponent.getActionComponent().putClientProperty("hideActionText", Boolean.TRUE);
        automationComponent.getActionComponent().putClientProperty("isAutoButton", Boolean.TRUE);

        return automationComponent;
    }

    private JComponent createWiderAutoModeButton(JComponent b) {
        // the following rigmarole is to make the button slightly wider
        JPanel p = new JPanel();
        p.setLayout(new GridBagLayout());
        p.add(b);
        return p;
    }

    /**
     * @return the status line object
     */
    MainStatusLine getStatusLine() {
        return statusLine;
    }

    public void setStatusLine(String status) {
        ThreadUtilities.invokeOnEventQueue(() -> statusLine.setStatusText(status));
    }

    private void setStandardStatusLineImmediately() {
        statusLine.reset();
    }

    /**
     * Make the status line display a standard message, make progress bar and abort button invisible
     */
    public void setStandardStatusLine() {
        ThreadUtilities.invokeOnEventQueue(this::setStandardStatusLineImmediately);
    }

    /**
     * Hide the progress bar if it is currently visible.
     */
    public void hideStatusProgress() {
        statusLine.setProgressPanelVisible(false);
        getStatusLine().setProgress(0);
    }

    private void setStatusLineImmediately(String str, int max) {
        statusLine.setStatusText(str);
        // A negative maximum means "unknown workload", e.g. the parallel prover (whose workers
        // commit concurrently).
        // Show the progress panel and let setProgressBarMaximum switch the bar to indeterminate
        // ("busy") mode so it animates, instead of hiding it and sitting frozen. A positive maximum
        // drives the normal determinate bar. (The panel is hidden again at task end via reset() /
        // hideStatusProgress().) A maximum of 0 hides the bar
        getStatusLine().setProgressBarMaximum(max);
        statusLine.setProgressPanelVisible(max != 0);
        statusLine.validate();
        statusLine.paintImmediately(0, 0, statusLine.getWidth(), statusLine.getHeight());
    }

    /**
     * Display the given message in the status line, make progress bar and abort button visible, set
     * the progress bar range to the given value, set the current progress to zero
     */
    public void setStatusLine(final String str, final int max) {
        ThreadUtilities.invokeOnEventQueue(() -> setStatusLineImmediately(str, max));
    }

    /**
     * Freeze the main window by blocking all input events, except those for the toolbar (i.e.
     * the abort button within the toolbar)
     */
    public void freezeExceptAutoModeButton() {
        if (!frozen) {
            frozen = true;

            Component glassPane = new BlockingGlassPane(getContentPane());
            setGlassPane(glassPane);
            glassPane.setVisible(true);
        }
    }

    public void unfreezeExceptAutoModeButton() {
        if (frozen) {
            getGlassPane().setVisible(false);
            frozen = false;
        }
    }

    /**
     * Update the sequent view.
     */
    public void makePrettyView() {
        if (getMediator().ensureProofLoaded()) {
            Services services = mediator.getServices();
            if (services != null) {
                getMediator().getNotationInfo().refresh(services);
            }
        }
        SwingUtilities.invokeLater(this::updateSequentView);
    }

    private void addToProofList(ProofAggregate plist) {
        proofList.addProof(plist);
        // TODO/Check: the code below emulates phantom actions. Check if this can be solved
        // differently
        // in particular as this side-effect is unexpected for a caller of the method
        // Moved it from the super class to here, as it is only the windowed version and not the
        // console ui that
        // needs it.
        for (Proof proof : plist.getProofs()) {
            new ProofLoadUserAction(getMediator(), proof).actionPerformed(null);
        }
    }

    /**
     * creates menubar entries and adds them to menu bar
     */
    private JMenuBar createMenuBar() {
        JMenuBar menuBar = new JMenuBar();
        menuBar.add(createFileMenu());
        menuBar.add(createViewMenu());
        menuBar.add(createProofMenu(null));
        menuBar.add(createOptionsMenu());
        KeYGuiExtensionFacade.addExtensionsToMainMenu(this, menuBar);
        menuBar.add(Box.createHorizontalGlue());
        menuBar.add(createHelpMenu());

        return menuBar;
    }

    private JMenu createFileMenu() {
        JMenu fileMenu = new JMenu("File");
        fileMenu.setMnemonic(KeyEvent.VK_F);

        fileMenu.add(openExampleAction);
        fileMenu.add(openFileAction);
        if (openMostRecentFileAction != null) {
            fileMenu.add(openMostRecentFileAction);
        }
        fileMenu.add(editMostRecentFileAction);
        fileMenu.add(saveFileAction);
        fileMenu.add(saveBundleAction);
        fileMenu.add(quickSaveAction);
        fileMenu.add(quickLoadAction);
        fileMenu.addSeparator();
        fileMenu.add(proofManagementAction);
        fileMenu.add(loadUserDefinedTacletsAction);
        JMenu submenu = new JMenu("Prove");
        fileMenu.add(submenu);

        submenu.add(loadUserDefinedTacletsForProvingAction);
        submenu.add(loadKeYTaclets);
        submenu.add(lemmaGenerationBatchModeAction);

        {
            RunAllProofsAction runAllProofsAction = new RunAllProofsAction(this);
            var rapItem = new JMenuItem(runAllProofsAction);
            final Consumer<Boolean> showRAPAction = active -> {
                if (active) {
                    submenu.add(rapItem);
                } else {
                    submenu.remove(rapItem);
                }
            };
            FeatureSettings.onAndActivate(FEATURE_BULK_UI_TEST, showRAPAction);
        }

        fileMenu.addSeparator();
        fileMenu.add(recentFileMenu.getMenu());
        fileMenu.addSeparator();
        fileMenu.add(exitMainAction);
        return fileMenu;
    }

    private JMenu createViewMenu() {
        JMenu view = new JMenu("View");
        view.setMnemonic(KeyEvent.VK_V);

        view.add(new JCheckBoxMenuItem(new PrettyPrintToggleAction(this)));
        view.add(new JCheckBoxMenuItem(unicodeToggleAction));
        view.add(new JCheckBoxMenuItem(new SyntaxHighlightingToggleAction(this)));
        view.add(termLabelMenu);
        view.add(new JCheckBoxMenuItem(hidePackagePrefixToggleAction));
        view.add(new JCheckBoxMenuItem(toggleSequentViewTooltipAction));
        view.add(new JCheckBoxMenuItem(toggleSourceViewTooltipAction));
        view.add(new JCheckBoxMenuItem(toogleProofTreeTooltipAction));

        view.addSeparator();
        {
            JMenu fontSize = new JMenu("Font Size");
            fontSize.add(new DecreaseFontSizeAction(this));
            fontSize.add(new IncreaseFontSizeAction(this));
            view.add(fontSize);
        }
        view.add(new ToolTipOptionsAction(this));

        view.add(new ProofDiffFrame.Action(this));

        view.addSeparator();

        view.add(createSelectionMenu());

        view.addSeparator();
        view.add(selectionBackAction);
        view.add(selectionForwardAction);
        view.addSeparator();

        return view;
    }

    private JMenu createSelectionMenu() {
        JMenu goalSelection = new JMenu("Select Goal");
        goalSelection.add(goalSelectAboveAction);
        goalSelection.add(goalSelectBelowAction);
        return goalSelection;
    }

    /**
     * Create the proof menu.
     *
     * @param selected a specific proof that the menu should work on, may be null
     * @return the menu
     */
    public JMenu createProofMenu(@Nullable Proof selected) {
        JMenu proof = new JMenu("Proof");
        proof.setMnemonic(KeyEvent.VK_P);

        if (selected == null) {
            JMenu automationMenu = new JMenu("Automation");
            for (Action action : automationActions) {
                JMenuItem item = new JMenuItem(action);
                automationMenu.add(item);
            }
            proof.add(automationMenu);
            GoalBackAction goalBack = new GoalBackAction(this, true);
            proof.addMenuListener(new MenuListener() {
                @Override
                public void menuSelected(MenuEvent e) {
                    /*
                     * we use this MenuListener to update the name only if the menu is shown since
                     * it
                     * would be slower to update the name (which means scanning all open and closed
                     * goals) at every selection change (via the KeYSelectionListener in
                     * GoalBackAction)
                     */
                    goalBack.updateName();
                }

                @Override
                public void menuDeselected(MenuEvent e) {
                }

                @Override
                public void menuCanceled(MenuEvent e) {
                }
            });
            proof.add(goalBack);
            proof.add(new PruneProofAction(this));
        }
        proof.add(new AbandonTaskAction(this, selected));
        if (selected == null) {
            proof.addSeparator();
            proof.add(new SearchInProofTreeAction(this));
            proof.add(new GotoNodeAction(this));
            proof.add(new SearchInSequentAction(this, sequentViewSearchBar));
            proof.add(new SearchNextAction(this, sequentViewSearchBar));
            proof.add(new SearchPreviousAction(this, sequentViewSearchBar));
            JMenu searchModeMenu = new JMenu("Search Mode");

            for (SequentViewSearchBar.SearchMode mode : SequentViewSearchBar.SearchMode.values()) {
                searchModeMenu.add(new SearchModeChangeAction(this, sequentViewSearchBar, mode));
            }

            proof.add(searchModeMenu);
        }
        proof.addSeparator();
        proof.add(new ShowUsedContractsAction(this, selected));
        // We merge the old window to view the active taclet options with the window for all active
        // settings
        // proof.add(new ShowActiveTactletOptionsAction(this, showActiveSettingsAction));
        proof.add(showActiveSettingsAction);
        proof.add(new ShowProofStatistics(this, selected));
        proof.add(new ShowKnownTypesAction(this, selected));
        return proof;
    }

    private JMenu createOptionsMenu() {
        JMenu options = new JMenu("Options");
        options.setMnemonic(KeyEvent.VK_O);

        options.add(SettingsManager.getActionShowSettings(this));
        // remove since taclet options should only be set through the general settings dialog
        // options.add(new TacletOptionsAction(this));
        options.add(new SMTOptionsAction(this));
        // options.add(setupSpeclangMenu()); // legacy since only JML supported
        options.addSeparator();
        options.add(new JCheckBoxMenuItem(new ToggleConfirmExitAction(this)));
        options.add(new JCheckBoxMenuItem(new AutoSave(this)));
        options.add(new MinimizeInteraction(this));
        options.add(new JCheckBoxMenuItem(new RightMouseClickToggleAction(this)));
        options.add(new JCheckBoxMenuItem(new EnsureSourceConsistencyToggleAction(this)));

        return options;
    }

    private JMenu createHelpMenu() {
        JMenu help = new JMenu("About");
        help.setMnemonic(KeyEvent.VK_A);

        help.add(new AboutAction(this));
        help.add(new KeYProjectHomepageAction(this));
        // help.add(new SystemInfoAction(this));
        help.add(new MenuSendFeedackAction(this));
        help.add(new CreateGithubIssueAction(this));
        help.add(new LicenseAction(this));
        return help;
    }

    /**
     * Update the selection menu for decision procedures using SMT solvers. Remove those SMT
     * solvers, that are not installed anymore, add those, that got installed.
     */
    public void updateSMTSelectMenu() {
        Collection<SolverTypeCollection> solverUnions = ProofIndependentSettings.DEFAULT_INSTANCE
                .getSMTSettings().getUsableSolverUnions();

        if (solverUnions.isEmpty()) {
            updateDPSelectionMenu();
        } else {
            updateDPSelectionMenu(solverUnions);
        }

    }

    /**
     * The reducer's {@code null} return is unreachable: it is only evaluated for a non-empty
     * item list, and the item list passed here is always empty ({@code null} array), suppressed
     * with a scoped key.
     */
    @SuppressWarnings("nullness:return.type.incompatible")
    private void updateDPSelectionMenu() {
        /*
         * No solvers available -> this leads to the empty item of the smtComponent being set. Thus,
         * the smtComponent will be deactivated until solvers become available.
         */
        smtComponent.setItems(null, actions -> null, 0);
    }

    private void updateDPSelectionMenu(Collection<SolverTypeCollection> unions) {
        int size = unions.size();
        SMTInvokeAction[] actions = new SMTInvokeAction[size];

        // create SMTInvokeActions for the given solver unions.
        int i = 0;
        for (SolverTypeCollection union : unions) {
            SMTInvokeAction action = new SMTInvokeAction(union, this);
            actions[i] = action;
            i++;
        }

        // Set the new selection items of the smtComponent.
        smtComponent.setItems(actions, collapseChoice, actions.length);

        // If more than one action can be selected, add the selectAll-button.
        if (actions.length > 1) {
            // The old selection listener is not needed anymore.
            if (selectAllListener != null) {
                smtComponent.removeListener(selectAllListener);
            }
            smtComponent.addComponent(separator);
            smtComponent.addComponent(selectAll);
            selectAll.setAction(new AbstractAction() {
                @Override
                public void actionPerformed(ActionEvent e) {
                    if (selectAll.isSelected()) {
                        smtComponent.selectMaxNumber();
                    } else {
                        smtComponent.deselectAll();
                    }
                }
            });
            /*
             * Set this stuff anew because for some reason it is not displayed anymore after setting
             * the action?
             */
            selectAll.setText("Select All");
            selectAll.setToolTipText("(De)select all menu items by (un)checking this");
            // Don't close the smtComponent's menu when clicking selectAll
            selectAll.putClientProperty("CheckBoxMenuItem.doNotCloseOnMouseClick", Boolean.TRUE);
            // The new selection listener checking whether all the current items or none of them
            // are selected and changing the selection status of selectAll accordingly.
            selectAllListener = e -> {
                if (smtComponent.getSelectedItems().length == actions.length
                        && !selectAll.isSelected()) {
                    selectAll.setSelected(true);
                } else if (smtComponent.getSelectedItems().length == 0
                        && selectAll.isSelected()) {
                    selectAll.setSelected(false);
                }
            };
            smtComponent.addListener(selectAllListener);
        } else {
            // If only one action is available, the selectAll button is not needed.
            smtComponent.removeComponent(selectAll);
            smtComponent.removeComponent(separator);
        }

    }

    @SuppressWarnings("unused")
    // currently not used because we only have one specification language
    private JMenuItem setupSpeclangMenu() {
        JMenu result = new JMenu("Specification Parser");
        ButtonGroup group = new ButtonGroup();
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();

        JRadioButtonMenuItem jmlButton =
            new JRadioButtonMenuItem("Source File Comments Are JML", gs.isUseJML());
        result.add(jmlButton);
        group.add(jmlButton);
        jmlButton.setIcon(IconFactory.jmlLogo(15));
        jmlButton.addActionListener(e -> {
            GeneralSettings gs12 = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
            gs12.setUseJML(true);
        });

        JRadioButtonMenuItem noneButton =
            new JRadioButtonMenuItem("Source File Comments Are Ignored", !gs.isUseJML());
        result.add(noneButton);
        group.add(noneButton);
        noneButton.addActionListener(e -> {
            GeneralSettings gs1 = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
            gs1.setUseJML(false);
        });

        return result;
    }

    public ProofTreeView getProofTreeView() {
        return proofTreeView;
    }

    /**
     * Returns the current goal view.
     */
    public CurrentGoalView getGoalView() {
        return currentGoalView;
    }

    public void addProblem(final ProofAggregate plist) {
        Runnable guiUpdater = () -> {
            disableCurrentGoalView = true;
            addToProofList(plist);
            getMediator().getSelectionModel().setSelectedProof(plist.getFirstProof());
            disableCurrentGoalView = false;
        };
        ThreadUtilities.invokeOnEventQueue(guiUpdater);
    }

    /*
     * Updates the sequent displayed in the main frame.
     */
    private synchronized void updateSequentView() {
        if (disableCurrentGoalView) {
            return;
        }
        final SequentView newSequentView;
        Proof selectedProof = getMediator().getSelectedProof();

        // if this is set we can skip calls to printSequent, since it is invoked in setSequentView
        // immediately anyways
        final boolean isPrintRunImmediately = SwingUtilities.isEventDispatchThread();
        if (selectedProof == null) {
            newSequentView = emptySequent;
        } else {
            Goal goal = getMediator().getSelectedGoal();
            if (goal != null && !goal.node().isClosed()) {
                currentGoalView.setPrinter(goal);

                if (!isPrintRunImmediately) {
                    currentGoalView.printSequent();
                }
                newSequentView = currentGoalView;
            } else {
                Sequent seq = getMediator().getSelectionModel().getSelectedSequent();
                Node selectedNode = getMediator().getSelectedNode();
                RuleApp ruleApp = getMediator().getSelectionModel().getSelectedRuleApp();
                if (selectedNode == null || seq == null) {
                    // a node and a sequent are expected for a loaded proof; without them the
                    // inner node view has nothing to display (the previous code crashed with an
                    // NPE inside its constructor)
                    newSequentView = emptySequent;
                } else {
                    newSequentView = new InnerNodeView(selectedProof, selectedNode, ruleApp, seq,
                        this);
                    if (!isPrintRunImmediately) {
                        newSequentView.printSequent();
                    }
                }
            }
        }
        if (newSequentView != currentGoalView) {
            currentGoalView.resetPrinter();
        }

        Runnable sequentUpdater = () -> {
            mainFrame.setSequentView(newSequentView);
            // always does printSequent if on the event thread
            sequentViewSearchBar.setSequentView(newSequentView);
        };

        if (isPrintRunImmediately) {
            try {
                sequentUpdater.run();
            } catch (RuntimeException ex) {
                // This is a quickfix for some situations where exceptions
                // in the UI update would corrupt the entire proof state
                // such that the entire app needs to be closed. Just print
                // the exception and pretend everything was good. (Like would
                // happen when incoked on the event queue.
                LOGGER.warn("Sequent updater exception", ex);
            }
        } else {
            SwingUtilities.invokeLater(sequentUpdater);
        }

    }

    /**
     * Scroll the sequent view to the specified y coordinate.
     *
     * @param y coordinate in pixels
     */
    public void scrollTo(int y) {
        mainFrame.scrollTo(y);
    }

    /**
     * Get the main frame for access to the sequent view
     *
     * @return the container for this main window.
     */
    public MainFrame getMainFrame() {
        return mainFrame;
    }

    void displayResults(String message) {
        LOGGER.debug("displaying results: {}", message);
        setStatusLine(message);
    }

    /**
     * informs the NotificationManager about an event
     *
     * @param event the NotificationEvent
     */
    public void notify(NotificationEvent event) {
        if (notificationManager != null) {
            notificationManager.handleNotificationEvent(event);
        }
    }

    public void popupInformationMessage(Object message, String title) {
        JOptionPane.showMessageDialog(this, message, title, JOptionPane.INFORMATION_MESSAGE);
    }

    public void popupWarning(Object message, String title) {
        JOptionPane.showMessageDialog(this, message, title, JOptionPane.WARNING_MESSAGE);
    }

    public TaskTree getProofList() {
        return proofList;
    }

    public RecentFileMenu getRecentFiles() {
        return recentFileMenu;
    }

    public WindowUserInterfaceControl getUserInterface() {
        return userInterface;
    }

    public @Nullable Action getOpenMostRecentFileAction() {
        return openMostRecentFileAction;
    }

    public Action getUnicodeToggleAction() {
        return unicodeToggleAction;
    }

    public Action getHidePackagePrefixToggleAction() {
        return hidePackagePrefixToggleAction;
    }

    /**
     * Store the properties of the named components under {@code component} to the system
     * preferences.
     * <p>
     * This uses the {@link Preferences} class to access the system preferences. Preferences are not
     * explicitly synchronised; this happens at application end using {@link #syncPreferences()}.
     * All components which are in the component tree are queried.
     *
     * @param component the non-null component whose preferences are to be saved
     * @see PreferenceSaver
     */
    public void savePreferences(Component component) {
        prefSaver.save(component);
    }

    /**
     * Load the properties of the named components under {@code component} from the system
     * preferences.
     * <p>
     * This uses the {@link Preferences} class to access the system preferences. All components
     * which are in the component tree are queried.
     *
     * @param component the non-null component whose preferences are to be set
     * @see PreferenceSaver
     */
    public void loadPreferences(Component component) {
        prefSaver.load(component);
    }

    /**
     * Synchronised the system properties with the background storage system.
     * <p>
     * This is typically called at application termination.
     *
     * @see PreferenceSaver
     */
    public void syncPreferences() {
        try {
            prefSaver.flush();
        } catch (BackingStoreException e) {
            // it is not tragic if the preferences cannot be stored.
            LOGGER.warn("Failed to save preferences", e);
        }
    }

    /**
     * <p>
     * Returns the {@link ExitMainAction} that is used to exit the {@link MainWindow}.
     * </p>
     * <p>
     * This functionality is required because for instance other projects like the Eclipse
     * integration has to close the main window.
     * </p>
     *
     * @return The used {@link ExitMainAction}.
     */
    public ExitMainAction getExitMainAction() {
        return exitMainAction;
    }

    /**
     * <p>
     * Returns the {@link NotificationManager}.
     * </p>
     * <p>
     * This functionality is required because in other project is it required to execute the
     * automatic mode without opening the result dialog which can be disabled in the
     * {@link NotificationManager}.
     * </p>
     *
     * @return
     */
    public NotificationManager getNotificationManager() {
        return notificationManager;
    }

    /**
     * A file to the menu of recent opened files.
     *
     * @see RecentFileMenu#addRecentFile(String, Profile, boolean, Configuration)
     */
    public void addRecentFile(@NonNull String absolutePath,
            @Nullable Profile profile,
            boolean singleJava,
            @Nullable Configuration additionalOption) {
        recentFileMenu.addRecentFile(absolutePath, profile, singleJava, additionalOption);
        // Files may be loaded without going through a file chooser (examples, recent files,
        // command line). Keep the next load/save chooser in the directory of the loaded file.
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .setLastUsedPath(absolutePath);
    }

    public void openExamples() {
        openExampleAction.actionPerformed(null);
    }

    /// @see WindowUserInterfaceControl#loadProblem(Path, Consumer)
    public void loadProblem(Path file, Consumer<ProblemLoader> configure) {
        getUserInterface().loadProblem(file, configure);
    }

    public void loadProblem(Path file) {
        getUserInterface().loadProblem(file);
    }

    public void loadProblem(Path file, List<Path> classPath, Path bootClassPath,
            List<Path> includes) {
        getUserInterface().loadProblem(file, classPath, bootClassPath, includes);
    }

    /**
     * Loads the proof with the given path from the proof bundle.
     *
     * @param proofBundle the path of the proof bundle
     * @param proofPath the path of the proof to load (relative to the root of the bundle ->
     *        filename only)
     */
    public void loadProofFromBundle(Path proofBundle, Path proofPath) {
        getUserInterface().loadProofFromBundle(proofBundle, proofPath);
    }

    /*
     * Retrieves supported term label names from profile and returns a sorted list of them.
     */
    public List<Name> getSortedTermLabelNames() {
        /*
         * Get list of labels from profile. This list is not always identical, since the used
         * Profile may change during execution.
         */
        return TermLabelVisibilityManager.getSortedTermLabelNames(getMediator().getProfile());
    }

    /**
     * Returns the {@link JToolBar} with the proof control.
     * <p>
     * This method is used by the Eclipse world to add additional features!
     *
     * @return The {@link JToolBar} with the proof control.
     */
    public JToolBar getControlToolBar() {
        return controlToolBar;
    }

    /**
     * Defines if taclet infos are shown or not.
     *
     * @param show {@code true} show taclet infos, {@code false} hide taclet infos.
     */
    public void setShowTacletInfo(boolean show) {
        mainFrame.setShowTacletInfo(show);
    }

    public boolean isShowTacletInfo() {
        return mainFrame.isShowTacletInfo();
    }

    public void setShowProofTreeTooltip(Object source) {
        toogleProofTreeTooltipAction
                .actionPerformed(new ActionEvent(proofTreeView, ActionEvent.ACTION_PERFORMED, ""));
    }

    public AutoModeAction getAutoModeAction() {
        return autoModeAction;
    }

    public CDockable getDockProofListView() {
        return dockProofListView;
    }

    public SingleCDockable getDockSourceView() {
        return dockSourceView;
    }

    public SingleCDockable getDockSequent() {
        return dockSequent;
    }

    public SourceViewFrame getSourceViewFrame() {
        return sourceViewFrame;
    }

    public CurrentGoalView getCurrentGoalView() {
        return currentGoalView;
    }

    /**
     * Glass pane that only delivers events for the status line (i.e. the abort button)
     * <p>
     * This has been partly taken from the GlassPaneDemo of the Java Tutorial
     */
    private static class BlockingGlassPane extends JComponent {
        /**
         *
         */
        private static final long serialVersionUID = 1218022319090988424L;
        private final GlassPaneListener listener;

        /**
         * The {@link GlassPaneListener} and the mouse/key listener registrations below receive
         * {@code this} while it is still under initialization (EISOP initialization check); the
         * listener only observes events that are dispatched after construction completes,
         * suppressed with scoped keys.
         */
        @SuppressWarnings({ "nullness:method.invocation.invalid",
            "nullness:argument.type.incompatible", "nullness:assignment.type.incompatible" })
        public BlockingGlassPane(Container contentPane) {
            setCursor(new Cursor(Cursor.WAIT_CURSOR));

            listener = new GlassPaneListener(this, contentPane);
            addMouseListener(listener);
            addMouseMotionListener(listener);
            addKeyListener(new KeyListener() {

                @Override
                public void keyPressed(KeyEvent e) {
                    e.consume();
                }

                @Override
                public void keyReleased(KeyEvent e) {
                    e.consume();

                }

                @Override
                public void keyTyped(KeyEvent e) {
                    e.consume();
                }

            });
        }
    }

    /**
     * Mouse listener for the glass pane that only delivers events for the status line (i.e. the
     * abort button)
     * <p>
     * This has been partly taken from the GlassPaneDemo of the Java Tutorial
     */
    private static class GlassPaneListener extends MouseInputAdapter {
        @Nullable
        Component currentComponent = null;
        final Component glassPane;
        final Container contentPane;

        public GlassPaneListener(Component glassPane, Container contentPane) {
            this.glassPane = glassPane;
            this.contentPane = contentPane;
        }

        @Override
        public void mouseMoved(MouseEvent e) {
            redispatchMouseEvent(e);
        }

        /*
         * We must forward at least the mouse drags that started with mouse presses over the check
         * box. Otherwise, when the user presses the check box then drags off, the check box isn't
         * disarmed -- it keeps its dark gray background or whatever its L&F uses to indicate that
         * the button is currently being pressed.
         */
        @Override
        public void mouseDragged(MouseEvent e) {
            redispatchMouseEvent(e);
        }

        @Override
        public void mouseClicked(MouseEvent e) {
            redispatchMouseEvent(e);
        }

        @Override
        public void mouseEntered(MouseEvent e) {
            redispatchMouseEvent(e);
        }

        @Override
        public void mouseExited(MouseEvent e) {
            redispatchMouseEvent(e);
        }

        @Override
        public void mousePressed(MouseEvent e) {
            redispatchMouseEvent(e);
        }

        @Override
        public void mouseReleased(MouseEvent e) {
            redispatchMouseEvent(e);
            currentComponent = null;
        }

        private void redispatchMouseEvent(MouseEvent e) {
            if (currentComponent != null) {
                dispatchForCurrentComponent(e);
            } else {
                int eventID = e.getID();
                Point glassPanePoint = e.getPoint();

                Point containerPoint =
                    SwingUtilities.convertPoint(glassPane, glassPanePoint, contentPane);
                Component component = SwingUtilities.getDeepestComponentAt(contentPane,
                    containerPoint.x, containerPoint.y);

                if (isLiveComponent(component)) {
                    if (eventID == MouseEvent.MOUSE_PRESSED) {
                        currentComponent = component;
                        dispatchForCurrentComponent(e);
                    }
                    glassPane.setCursor(new Cursor(Cursor.DEFAULT_CURSOR));
                } else {
                    glassPane.setCursor(new Cursor(Cursor.WAIT_CURSOR));
                }

            }
        }

        // FIXME This is not really good.
        private boolean isLiveComponent(@Nullable Component c) {
            // this is not the most elegant way to identify the right
            // components, but it scales well ;-)
            while (c != null) {
                if (c instanceof JComponent jc
                        && jc.getClientProperty("isAutoButton") == Boolean.TRUE) {
                    return true;
                }
                c = c.getParent();
            }
            return false;
        }

        // getModifiers() is deliberately kept: getModifiersEx() would freeze the stop button
        // while the modal state is active (see comment on the call below).
        @SuppressWarnings("deprecation")
        private void dispatchForCurrentComponent(MouseEvent e) {
            @Nullable
            Component target = currentComponent;
            if (target == null) {
                // no live component is currently tracked under the glass pane
                return;
            }
            Point glassPanePoint = e.getPoint();
            Point componentPoint =
                SwingUtilities.convertPoint(glassPane, glassPanePoint, target);
            if (componentPoint == null) {
                // the live component is not part of the glass pane's containment hierarchy
                return;
            }
            target.dispatchEvent(new MouseEvent(target, e.getID(), e.getWhen(),
                // do not use as it freezes the stop button: e.getModifiersEx(),
                e.getModifiers(), componentPoint.x, componentPoint.y, e.getClickCount(),
                e.isPopupTrigger()));
        }
    }

    /**
     * invoked if a frame that wants modal access is opened
     */
    class MainGUIListener implements GUIListener {

        private @Nullable Set<Component> doNotReenable;

        private void enableMenuBar(JMenuBar m, boolean b) {
            for (int i = 0; i < m.getMenuCount(); i++) {
                JMenu menu = m.getMenu(i);
                if (menu != null) {
                    // otherwise it is a spacer
                    menu.setEnabled(b);
                }
            }
        }

        private void setToolBarDisabled() {
            assert EventQueue.isDispatchThread() : "toolbar disabled from wrong thread";
            // work on a local copy so the (nullable) field's contents can be used without
            // dereferencing the field itself
            Set<Component> disabled = new LinkedHashSet<>();
            doNotReenable = disabled;
            Component[] cs = controlToolBar.getComponents();
            for (Component component : cs) {
                if (!component.isEnabled()) {
                    disabled.add(component);
                }
                component.setEnabled(false);
            }
            cs = fileOpToolBar.getComponents();
            for (Component c : cs) {
                if (!c.isEnabled()) {
                    disabled.add(c);
                }
                c.setEnabled(false);
            }
        }

        private void setToolBarEnabled() {
            assert EventQueue.isDispatchThread() : "toolbar enabled from wrong thread";
            Set<Component> disabled = doNotReenable;
            if (disabled == null) {
                // bug #1105 occurred
                LOGGER.debug("toolbar enabled w/o prior disable");
                return;
            }

            Component[] cs = controlToolBar.getComponents();
            for (Component component : cs) {
                if (!disabled.contains(component)) {
                    component.setEnabled(true);
                }
            }
            cs = fileOpToolBar.getComponents();
            for (Component c : cs) {
                if (!disabled.contains(c)) {
                    c.setEnabled(true);
                }
            }

            doNotReenable = null;
        }

        @Override
        public void modalDialogOpened(EventObject e) {
            if (e.getSource() instanceof ApplyTacletDialog) {
                // disable all elements except the sequent window (drag'n'drop !) ...
                JMenuBar menuBar = MainWindow.this.getJMenuBar();
                if (menuBar != null) {
                    enableMenuBar(menuBar, false);
                }
                MainWindow.this.mainFrame.setEnabled(false);
                // mainWindowTabbedPane.setEnabledForAllTabs(false);
                setToolBarDisabled();
            } else {
                // disable the whole main window ...
                MainWindow.this.setEnabled(false);
            }
        }

        /**
         * invoked if a frame that wants modal access is closed
         */
        @Override
        public void modalDialogClosed(EventObject e) {
            if (e.getSource() instanceof ApplyTacletDialog) {
                // enable all previously disabled elements ...
                JMenuBar menuBar = MainWindow.this.getJMenuBar();
                if (menuBar != null) {
                    enableMenuBar(menuBar, true);
                }
                MainWindow.this.mainFrame.setEnabled(true);
                // mainWindowTabbedPane.setEnabledForAllTabs(true);
                setToolBarEnabled();
            } else {
                // enable the whole main window ...
                MainWindow.this.setEnabled(true);
            }
        }

        @Override
        public void shutDown(EventObject e) {
            MainWindow.this.notify(new ExitKeYEvent());
            MainWindow.this.setVisible(false);
        }

    }

    class MainProofListener
            implements AutoModeListener, KeYSelectionListener, PropertyChangeListener {

        @Nullable
        Proof proof = null;

        /**
         * focused node has changed
         */
        @Override
        public synchronized void selectedNodeChanged(KeYSelectionEvent<Node> e) {
            if (disableCurrentGoalView) {
                return;
            }
            SwingUtilities.invokeLater(MainWindow.this::updateSequentView);
        }

        /**
         * the selected proof has changed (e.g. a new proof has been loaded)
         */
        @Override
        public synchronized void selectedProofChanged(KeYSelectionEvent<Proof> e) {
            if (disableCurrentGoalView) {
                return;
            }
            LOGGER.debug("Main: initialize with new proof");

            if (proof != null && !proof.isDisposed()) {
                proof.getSettings().getStrategySettings().removePropertyChangeListener(this);
            }
            proof = e.getSource().getSelectedProof();
            if (proof != null) {
                proof.getSettings().getStrategySettings().removePropertyChangeListener(this);
            }

            disableCurrentGoalView = false;
            makePrettyView();
        }

        /**
         * invoked if automatic execution has started
         */
        @Override
        public synchronized void autoModeStarted(ProofEvent e) {
            LOGGER.debug("Automode started");
            disableCurrentGoalView = true;
            getMediator().removeKeYSelectionListener(proofListener);
            freezeExceptAutoModeButton();
        }

        /**
         * invoked if automatic execution has stopped
         */
        @Override
        public synchronized void autoModeStopped(ProofEvent e) {
            LOGGER.debug("Automode stopped");
            unfreezeExceptAutoModeButton();
            disableCurrentGoalView = false;
            getMediator().addKeYSelectionListenerChecked(proofListener);
            // Refresh the sequent view from the final state explicitly. The selection listener was
            // detached for the duration of the run, so the view would otherwise only update if a
            // selectedNodeChanged event happens to fire afterwards -- which is not guaranteed (the
            // run may end with the selection unchanged), leaving the displayed sequent stale.
            SwingUtilities.invokeLater(MainWindow.this::updateSequentView);
        }

        @Override
        public synchronized void propertyChange(PropertyChangeEvent evt) {
            if (proof != null && proof.getSettings().getStrategySettings() == evt.getSource()) {
                // updateAutoModeConfigButton();
            }
        }
    }

    private final class DPEnableControl implements KeYSelectionListener {

        private void enable(boolean b) {
            smtComponent.setEnabled(b);
        }

        @Override
        public void selectedProofChanged(KeYSelectionEvent<Proof> e) {
            handleProof(e.getSource().getSelectedProof());
        }

        private void handleProof(@Nullable Proof p) {
            if (p != null) {
                enable(!p.closed());
            } else {
                enable(false);
            }
        }

        @Override
        public void selectedNodeChanged(KeYSelectionEvent<Node> e) {
            handleProof(e.getSource().getSelectedProof());
        }

    }

    /**
     * Update other UI components based on the new sequent view.
     *
     * @param sequentView the sequent view to show
     */
    public void setSequentView(SequentView sequentView) {
        sequentViewSearchBar.setSequentView(sequentView);
    }
}
