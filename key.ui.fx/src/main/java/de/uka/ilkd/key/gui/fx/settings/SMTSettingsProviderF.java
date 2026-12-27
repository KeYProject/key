/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx.settings;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import javafx.scene.Node;
import javafx.scene.control.CheckBox;
import javafx.scene.control.ComboBox;
import javafx.scene.control.Spinner;
import javafx.scene.control.TextField;

import de.uka.ilkd.key.gui.fx.MainWindowF;
import de.uka.ilkd.key.settings.FeatureSettings;
import de.uka.ilkd.key.settings.ProofIndependentSMTSettings;
import de.uka.ilkd.key.settings.ProofIndependentSMTSettings.ProgressMode;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.smt.solvertypes.SolverType;
import de.uka.ilkd.key.smt.solvertypes.SolverTypes;

/**
 * Settings provider for the SMT solvers, counter-part of
 * {@code de.uka.ilkd.key.gui.smt.settings.SMTSettingsProvider} of the Swing module
 * {@code key.ui} (registered there as {@code SettingsManager.SMT_SETTINGS}, the target of the
 * Options | SMT Solvers… action).
 * <p>
 * The panel shows one check box per available solver (from the pure-Java
 * {@link SolverTypes#getSolverTypes()}, key.core) and the SMT options that persist 1:1 on
 * {@link ProofIndependentSMTSettings}. All values are read in {@link #getPanel(MainWindowF)}
 * from {@link ProofIndependentSettings#DEFAULT_INSTANCE} and written back in
 * {@link #apply(MainWindowF)}, like the Swing original's {@code getPanel} (clone)/{@code
 * applySettings} ({@code settings.copy}) pair, SMTSettingsProvider.java:172-183.
 */
public class SMTSettingsProviderF extends SettingsPanelF implements SettingsProviderF {

    public static final String PROGRESS_MODE_USER =
        "Progress dialog remains open after executing solvers";
    public static final String PROGRESS_MODE_CLOSE =
        "Close progress dialog after all solvers have finished";
    public static final String PROGRESS_MODE_CLOSE_FIRST =
        "Close progress dialog after the first solver has finished";
    public static final String INFO_BOUND =
        "Bitvector size for this type. Use a value larger than 0.";
    public static final String INFO_SAVE_TO_FILE_PANEL =
        """
                Activate this option to store the translations that are handed over to the externals solvers:
                        1. Choose the folder.
                        2. Specify the filename:
                             %s: the solver's name
                             %d: date
                             %t: time
                             %i: the goal's number
                           Example: /home/translations/%d_%t_%i_%s.txt"
                Remark: After every restart of KeY this option is deactivated.""";
    public static final String INFO_PROGRESS_MODE_BOX =
        """
                1. Option: The progress dialog remains open after executing the solvers so that the user can decide whether he wants to accept the results.
                2. Option: The progress dialog is closed once the external provers have done their work or the time limit has been exceeded.""";
    public static final String INFO_CHECK_FOR_SUPPORT =
        """
                If this option is activated, each time before a solver is started it is checked whether the version of that solver is supported. If the version is not supported, a warning is presented in the progress dialog.""";
    public static final String INFO_MAX_PROCESSES =
        "Maximal number or processes that are allowed to run concurrently";
    public static final String INFO_TIMEOUT_FIELD =
        """
                Timeout for the external solvers in seconds. Fractions of a second are allowed. Example: 6.5
                """;
    private static final String[] PROGRESS_MODE_LABELS = { PROGRESS_MODE_USER, PROGRESS_MODE_CLOSE,
        PROGRESS_MODE_CLOSE_FIRST };

    /**
     * One check box per solver type, in the {@code SolverTypes.getSolverTypes()} order.
     * <p>
     * menu: MP4 — the checks mirror the solver selection of the settings
     * ({@code ProofIndependentSMTSettings.containsSolver}), the selection state is persisted as
     * the active solver name ({@code setActiveSolver}, the setter the Swing SMT toolbar writes
     * via {@code setActiveSolverUnion} → {@code setActiveSolver},
     * ProofIndependentSMTSettings.java:475-480): there is no add/remove API for the
     * {@code solverTypes} collection, so a deselected box cannot remove the solver from the
     * settings list (KNOWN-DEFERRED, see {@link #apply(MainWindowF)}).
     */
    private final Map<SolverType, CheckBox> solverChecks = new LinkedHashMap<>();

    /** menu: MP4 — 1:1 persisted toggle (Swing property {@code SHOW_SMT_RES_DIA}). */
    private CheckBox chkShowResultsAfterExecution;

    /**
     * menu: MP4 — 1:1 persisted toggle (Swing property {@code PROP_STORE_SMT_TRANSLATION_FILE}).
     */
    private CheckBox chkStoreSMTTranslationToFile;

    /**
     * menu: MP4 — 1:1 persisted toggle (Swing property {@code PROP_STORE_TACLET_TRANSLATION_FILE}).
     */
    private CheckBox chkStoreTacletTranslationToFile;

    /**
     * menu: MP4 — 1:1 persisted toggle (Swing property {@code SOLVER_ENABLED_ON_LOAD}; the
     * "Enable SMT solvers when loading proofs" check of the Swing provider,
     * SMTSettingsProvider.java:238-242).
     */
    private CheckBox chkEnableOnLoad;

    private TextField saveToFileField;
    private ComboBox<String> progressModeBox;
    private Spinner<Integer> maxProcessesField;
    private Spinner<Double> timeoutField;
    private Spinner<Integer> intBoundField;
    private Spinner<Integer> seqBoundField;
    private Spinner<Integer> objectBoundField;
    private Spinner<Integer> locsetBoundField;
    private CheckBox chkCheckForSupport;

    /** Creates the provider and builds the form once (the panel is reused). */
    public SMTSettingsProviderF() {
        setHeaderText(getDescription());

        // menu: MP4 — SolverTypes.getSolverTypes() is pure Java (key.core, service-loaded
        // solver properties), the check states come from the settings in getPanel.
        addSeparator("SMT Solvers");
        for (SolverType type : SolverTypes.getSolverTypes()) {
            solverChecks.put(type, addCheckBox(type.getName(), "", false));
        }

        addSeparator("SMT Options");
        chkShowResultsAfterExecution =
            addCheckBox("Show results after execution", "", false);
        chkStoreSMTTranslationToFile = addCheckBox("Store SMT translation to file", "", false);
        chkStoreTacletTranslationToFile =
            addCheckBox("Store taclet translation to file", "", false);
        chkEnableOnLoad = addCheckBox("Enable SMT solvers when loading proofs", "", true);
        saveToFileField = addFileChooserPanel("Store translation to file:", "",
            INFO_SAVE_TO_FILE_PANEL, true, null);
        progressModeBox = addComboBox("", INFO_PROGRESS_MODE_BOX, PROGRESS_MODE_LABELS);
        timeoutField = addDoubleNumberField("Timeout:", 0.0, (double) Long.MAX_VALUE, 1.0, 0.0,
            INFO_TIMEOUT_FIELD, null);
        maxProcessesField = addIntNumberField("Concurrent processes:", 0, Integer.MAX_VALUE, 1,
            0, INFO_MAX_PROCESSES, null);
        intBoundField = addIntNumberField("Integer bound:", 0, Integer.MAX_VALUE, 1, 0,
            INFO_BOUND, null);
        seqBoundField = addIntNumberField("Seq bound:", 0, Integer.MAX_VALUE, 1, 0, INFO_BOUND,
            null);
        objectBoundField = addIntNumberField("Object bound:", 0, Integer.MAX_VALUE, 1, 0,
            INFO_BOUND, null);
        locsetBoundField = addIntNumberField("LocSet bound:", 0, Integer.MAX_VALUE, 1, 0,
            INFO_BOUND, null);
        chkCheckForSupport = addCheckBox("Check for support when a solver is started",
            INFO_CHECK_FOR_SUPPORT, false);

        refreshFromSettings();

        // menu: MP4 — one per-solver child panel per available solver type, like the Swing
        // SMTSettingsProvider (SMTSettingsProvider.java:155-158): only those types that are
        // actually theoretically available according to the settings (containsSolver).
        children = new ArrayList<>();
        ProofIndependentSMTSettings smtSettings =
            ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings();
        // reviewer request: the SMT translation option panels are ported as tree children like
        // the Swing provider adds them before the per-solver panels (SMTSettingsProvider.java
        // :140-144); with the feature flag off, the options of the experimental solvers are
        // hidden as well (SMTSettingsProvider.java:145-147)
        children.add(new TacletTranslationOptionsF());
        children.add(new NewTranslationOptionsF());
        java.util.List<SolverType> solverTypes =
            new ArrayList<>(SolverTypes.getSolverTypes());
        if (FeatureSettings.isFeatureActivated(FEATURE_SMT_TRANSLATION_OPTIONS)) {
            children.add(new TranslationOptionsF());
        } else {
            solverTypes.removeAll(SolverTypes.getExperimentalSolvers());
        }
        for (SolverType type : solverTypes) {
            if (smtSettings.containsSolver(type)) {
                children.add(new SolverOptionsF(type));
            }
        }
    }

    /**
     * The feature flag that unhides the old-translation options panel (Swing
     * {@code SMTSettingsProvider.FEATURE_SMT_TRANSLATION_OPTIONS}, SMTSettingsProvider.java
     * :105-106); the feature is registered here unless a Swing port already enrolled it (the
     * {@link FeatureSettings.Feature} record constructor adds every created feature to the
     * registry).
     */
    private static final FeatureSettings.Feature FEATURE_SMT_TRANSLATION_OPTIONS =
        FeatureSettings.Feature.FEATURES.stream()
                .filter(f -> "SMT_TRANS_OPTIONS".equals(f.id())).findFirst()
                .orElseGet(() -> FeatureSettings.createFeature("SMT_TRANS_OPTIONS"));

    /**
     * One {@link SolverOptionsF} child panel per solver type that the settings know
     * (Swing {@code SMTSettingsProvider.getChildren}, SMTSettingsProvider.java:155-163), built
     * in the constructor and shown as tree children in the settings dialog.
     */
    private List<SettingsProviderF> children;

    @Override
    public List<SettingsProviderF> getChildProviders() {
        return children;
    }

    @Override
    public String getDescription() {
        return "SMT";
    }

    @Override
    public Node getPanel(MainWindowF window) {
        // like the Swing original, re-read the current settings on every getPanel
        // (SMTSettingsProvider.java:172-176 prepares a clone there; here the same values are
        // read directly and the write-back happens in apply).
        refreshFromSettings();
        return this;
    }

    /**
     * Re-reads the current settings into the input components (Swing
     * {@code setSmtSettings}, SMTSettingsProvider.java:258-271).
     */
    private void refreshFromSettings() {
        ProofIndependentSMTSettings settings =
            ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings();
        for (Map.Entry<SolverType, CheckBox> entry : solverChecks.entrySet()) {
            entry.getValue().setSelected(settings.containsSolver(entry.getKey()));
        }
        chkShowResultsAfterExecution.setSelected(settings.isShowResultsAfterExecution());
        chkStoreSMTTranslationToFile.setSelected(settings.isStoreSMTTranslationToFile());
        chkStoreTacletTranslationToFile.setSelected(settings.isStoreTacletTranslationToFile());
        chkEnableOnLoad.setSelected(settings.isEnableOnLoad());
        saveToFileField.setText(settings.getPathForSMTTranslation());
        int mode = settings.getModeOfProgressDialog().ordinal();
        progressModeBox.getSelectionModel()
                .select(mode >= 0 && mode < PROGRESS_MODE_LABELS.length ? mode : 0);
        timeoutField.getValueFactory().setValue(((double) settings.getTimeout()) / 1000.0);
        maxProcessesField.getValueFactory().setValue(settings.getMaxConcurrentProcesses());
        intBoundField.getValueFactory().setValue(clampBound(settings.getIntBound()));
        seqBoundField.getValueFactory().setValue(clampBound(settings.getSeqBound()));
        objectBoundField.getValueFactory().setValue(clampBound(settings.getObjectBound()));
        locsetBoundField.getValueFactory().setValue(clampBound(settings.getLocsetBound()));
        chkCheckForSupport.setSelected(settings.isCheckForSupport());
    }

    private static int clampBound(long bound) {
        return (int) Math.max(0, Math.min(Integer.MAX_VALUE, bound));
    }

    @Override
    public void apply(MainWindowF window) throws InvalidSettingsInputExceptionF {
        ProofIndependentSMTSettings settings =
            ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings();
        // menu: MP4 — the settings API persists a single active solver name (the Swing SMT
        // toolbar selection writes it via setActiveSolverUnion → setActiveSolver,
        // MainWindow.java:744-750); a checked box stores its solver as the active solver, an
        // unchecked box cannot remove the solver from the settings' solverTypes collection
        // (no add/remove API, KNOWN-DEFERRED, see solverChecks).
        for (Map.Entry<SolverType, CheckBox> entry : solverChecks.entrySet()) {
            if (entry.getValue().isSelected()) {
                settings.setActiveSolver(entry.getKey().getName());
            }
        }
        settings.setShowResultsAfterExecution(chkShowResultsAfterExecution.isSelected());
        settings.setStoreSMTTranslationToFile(chkStoreSMTTranslationToFile.isSelected());
        settings.setStoreTacletTranslationToFile(chkStoreTacletTranslationToFile.isSelected());
        settings.setEnableOnLoad(chkEnableOnLoad.isSelected());
        settings.setPathForSMTTranslation(saveToFileField.getText());
        ProgressMode[] modes = ProgressMode.values();
        int modeIndex = progressModeBox.getSelectionModel().getSelectedIndex();
        if (modeIndex >= 0 && modeIndex < modes.length) {
            settings.setModeOfProgressDialog(modes[modeIndex]);
        }
        settings.setTimeout((long) Math.floor(timeoutField.getValue() * 1000.0));
        settings.setMaxConcurrentProcesses(maxProcessesField.getValue());
        settings.setIntBound(intBoundField.getValue().longValue());
        settings.setSeqBound(seqBoundField.getValue().longValue());
        settings.setObjectBound(objectBoundField.getValue().longValue());
        settings.setLocsetBound(locsetBoundField.getValue().longValue());
        settings.setCheckForSupport(chkCheckForSupport.isSelected());
        if (window != null) {
            window.updateSMTSelectMenu();
        }
    }

    // menu: MP4 — no priority override, like the Swing SMTSettingsProvider (the default
    // priority 0 places SMT between "Appearance & Behaviour" (MIN_VALUE) and the javac options
    // (10000), the same relative order as the Swing SettingsManager registration).
}
