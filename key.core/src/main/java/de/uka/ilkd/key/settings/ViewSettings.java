/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.util.List;
import java.util.Properties;
import java.util.Set;
import javax.swing.*;

import org.jspecify.annotations.NullMarked;

/**
 * This class encapsulates information about: 1) relative font size in the prover view 2) the
 * maximal number of lines a tooltip with instantiated SchemaVariables is allowed to have. If this
 * number is exceeded no SchemaVariables get instantiated in the displayed tooltip. 3) whether
 * intermediate proofsteps should be hidden in the proof tree view
 * <br />
 * (see also StandardUISettings)
 *
 * @author unknown
 * @author weigl
 */
@NullMarked
public class ViewSettings extends AbstractPropertiesSettings {

    private static final String CLUTTER_RULES = "clutterRules";

    private static final String CLUTTER_RULES_DEFAULT = "cut_direct_r,cut_direct_l,"
        + "case_distinction_r,case_distinction_l,local_cut,commute_and_2,commute_or_2,"
        + "boxToDiamond,pullOut,typeStatic,less_is_total,less_zero_is_total,apply_eq_monomials,"
        + "eqTermCut,instAll,instEx,divIncreasingPos,divIncreasingNeg,jmodUnique1,jmodeUnique2,"
        + "jmodjmod,jmodDivisble,jdivAddMultDenom,jmodAltZero,add_non_neq_square,divide_geq,"
        + "add_greatereq,geq_add_one,leq_add_one,polySimp_addOrder,polySimp_expand,add_lesseq,"
        + "divide_equation,equal_add_one,add_eq";

    private static final String CLUTTER_RULESSETS = "clutterRuleSets";

    private static final String CLUTTER_RULESETS_DEFAULT = "notHumanReadable,obsolete,"
        + "pullOutQuantifierAll,inEqSimp_commute,inEqSimp_expand,pullOutQuantifierEx,"
        + "inEqSimp_nonLin_divide,inEqSimp_special_nonLin,inEqSimp_nonLin,inEqSimp_nonLin_multiply,"
        + "polySimp_normalise,polySimp_directEquations";

    /**
     * default max number of displayed tooltip lines is 40
     */
    private static final String MAX_TOOLTIP_LINES_KEY = "MaxTooltipLines";

    /**
     * Show the Load examples dialog window on startup by default
     */
    private static final String SHOW_LOAD_EXAMPLES_DIALOG = "ShowLoadExamplesDialog";

    /**
     * do not print the find, varcond and heuristics part of taclets in the TacletMenu by default
     */
    private static final String SHOW_WHOLE_TACLET = "ShowWholeTaclet";

    /**
     * default font size
     */
    private static final String FONT_INDEX = "FontIndex";

    /**
     * do not hide intermediate proofsteps by default
     */
    private static final String HIDE_INTERMEDIATE_PROOFSTEPS = "HideIntermediateProofsteps";

    private static final String HIDE_AUTOMODE_PROOFSTEPS = "HideAutomodeProofsteps";

    /**
     * do not hide closed subtrees by default
     */
    private static final String HIDE_CLOSED_SUBTREES = "HideClosedSubtrees";

    /// Property name for property [#lookAndFeel]
    public static final String PROP_LOOK_AND_FEEL = "LookAndFeel";

    /// Property name for property [#defaultLookAndFeelDecorated]
    public static final String PROP_DEFAULT_LOOK_AND_FEEL_DECORATED = "defaultLookAndFeelDecorated";

    private static final String SHOW_JAVA_WARNING = "ShowJavaWarning";

    /**
     * Pretty Syntax is true by default, use Unicode symbols not
     */
    public static final String PRETTY_SYNTAX = "PrettySyntax";

    /**
     *
     */
    public static final String USE_UNICODE = "UseUnicodeSymbols";

    /**
     *
     */
    public static final String SYNTAX_HIGHLIGHTING = "SyntaxHighlighting";

    /**
     *
     */
    public static final String HIDE_PACKAGE_PREFIX = "HidePackagePrefix";

    /**
     * confirm exiting by default
     */
    private static final String CONFIRM_EXIT = "ConfirmExit";

    /**
     * use the classic (pre-2026) taclet instantiation dialog instead of the redesigned one
     */
    private static final String USE_CLASSIC_TACLET_DIALOG = "UseClassicTacletDialog";

    /**
     * Heatmap options property
     */
    private static final String HEATMAP_OPTIONS = "HeatmapOptions";

    private static final String FONT_SIZE_FACTOR = "uiFontSizeFactor";

    private static final String SEQUENT_VIEW_TOOLTIP = "SequentViewTooltips";

    /**
     * this setting enables/disables tool tips in the source view
     */
    private static final String SOURCE_VIEW_TOOLTIP = "SourceViewTooltips";

    /**
     * this setting enables/disables tool tips in the proof tree
     */
    private static final String PROOF_TREE_TOOLTIP = "ProofTreeTooltips";

    /**
     * this setting enables/disables the linearized display of the proof tree
     */
    private static final String PROOF_TREE_LINEARIZED = "ProofTreeLinearized";

    /**
     * this setting decides whether the proof tree displays One Step Simplifier nodes expanded
     */
    private static final String PROOF_TREE_EXPAND_OSS_NODES = "ProofTreeExpandOSSNodes";

    /**
     * this setting enables/disables the taclet info below the sequent of inner nodes
     */
    private static final String SHOW_TACLET_INFO = "ShowTacletInfo";

    private static final String HIGHLIGHT_ORIGIN = "HighlightOrigin";
    /**
     *
     */
    private static final String NOTIFY_LOAD_BEHAVIOUR = "notifyLoadBehaviour";
    /**
     *
     */
    private static final String SHOW_UNINSTANTIATED_TACLET = "showUninstantiatedTaclet";
    /**
     * Show heatmap for sequent formulas (true) or terms (false)
     */
    private static final String HEATMAP_SHOW = "Heatmap_enabled";
    /**
     *
     */
    private static final String HEATMAP_SF = "Heatmap_sf";
    /**
     *
     */
    private static final String HEATMAP_NEWEST = "Heatmap_newest";
    /**
     *
     */
    private static final String HEATMAP_MAXAGE = "Heatmap_maxAge";

    private static final String HIDE_INTERACTIVE_GOALS = "hideInteractiveGoals";

    /**
     * A list of bookmark of favourite folders of the user. Can be manipulated with
     * {@code de.uka.ilkd.key.gui.KeYFileChooserBookmarkPanel}.
     */
    private static final String USER_FOLDER_BOOKMARKS = "folderBookmarks";

    private static final String NOTIFICATION_AFTER_MACRO = "[View]notificationAfterMacro";

    private static final String LOOK_AND_FEEL_DEFAULT =
        UIManager.getCrossPlatformLookAndFeelClassName();

    public static final String NOTIFICATION_ALWAYS = "Always";
    public static final String NOTIFICATION_UNFOCUSED = "When not focused";
    public static final String NOTIFICATION_NEVER = "Never";

    /**
     * Show Taclet uninstantiated in tooltip -- for learning
     */
    private final PropertyEntry<Boolean> showUninstantiatedTaclet =
        createBooleanProperty(SHOW_UNINSTANTIATED_TACLET, true);
    private final PropertyEntry<Boolean> showHeatmap = createBooleanProperty(HEATMAP_SHOW, false);
    private final PropertyEntry<Boolean> heatmapSF = createBooleanProperty(HEATMAP_SF, true);
    /**
     * Highlight most recent formulas/terms (true) or all formulas/terms below specified age (false)
     */
    private final PropertyEntry<Boolean> heatmapNewest =
        createBooleanProperty(HEATMAP_NEWEST, true);
    /**
     * Maximum age/number of newest terms/formulas for heatmap highlighting
     */
    private final PropertyEntry<Integer> maxAgeForHeatmap =
        createIntegerProperty(HEATMAP_MAXAGE, 5);
    private final PropertyEntry<Double> uiFontSizeFactor =
        createDoubleProperty(FONT_SIZE_FACTOR, 1.0);
    private final PropertyEntry<Integer> maxTooltipLines =
        createIntegerProperty(MAX_TOOLTIP_LINES_KEY, 40);
    private final PropertyEntry<Boolean> hideIntermediateProofsteps =
        createBooleanProperty(HIDE_INTERMEDIATE_PROOFSTEPS, false);
    private final PropertyEntry<Boolean> hideAutomodeProofsteps =
        createBooleanProperty(HIDE_AUTOMODE_PROOFSTEPS, false);
    private final PropertyEntry<Boolean> hideClosedSubtrees =
        createBooleanProperty(HIDE_CLOSED_SUBTREES, false);
    private final PropertyEntry<Boolean> notifyLoadBehaviour =
        createBooleanProperty(NOTIFY_LOAD_BEHAVIOUR, false);
    private final PropertyEntry<Boolean> usePretty = createBooleanProperty(PRETTY_SYNTAX, true);
    private final PropertyEntry<Boolean> useUnicode = createBooleanProperty(USE_UNICODE, false);
    private final PropertyEntry<Boolean> useSyntaxHighlighting =
        createBooleanProperty(SYNTAX_HIGHLIGHTING, true);
    private final PropertyEntry<Boolean> hidePackagePrefix =
        createBooleanProperty(HIDE_PACKAGE_PREFIX, false);
    private final PropertyEntry<Boolean> confirmExit = createBooleanProperty(CONFIRM_EXIT, true);
    private final PropertyEntry<Boolean> useClassicTacletDialog =
        createBooleanProperty(USE_CLASSIC_TACLET_DIALOG, false);
    private final PropertyEntry<Boolean> showLoadExamplesDialog =
        createBooleanProperty(SHOW_LOAD_EXAMPLES_DIALOG, true);
    private final PropertyEntry<Boolean> showWholeTaclet =
        createBooleanProperty(SHOW_WHOLE_TACLET, false);
    private final PropertyEntry<Integer> sizeIndex = createIntegerProperty(FONT_INDEX, 2);
    private final PropertyEntry<String> lookAndFeel =
        createStringProperty(PROP_LOOK_AND_FEEL, LOOK_AND_FEEL_DEFAULT);
    /// Boolean flag, if activate the LAF draws the decoration by itself. e.g., FlatLAF. We disable
    /// it by default, because it prevents the main window to be dragged properly with some LAFs.
    private final PropertyEntry<Boolean> defaultLookAndFeelDecorated =
        createBooleanProperty(PROP_DEFAULT_LOOK_AND_FEEL_DECORATED, false);
    private final PropertyEntry<Boolean> showSequentViewTooltips =
        createBooleanProperty(SEQUENT_VIEW_TOOLTIP, true);
    private final PropertyEntry<Boolean> showSourceViewTooltips =
        createBooleanProperty(SOURCE_VIEW_TOOLTIP, true);
    private final PropertyEntry<Boolean> showProofTreeTooltips =
        createBooleanProperty(PROOF_TREE_TOOLTIP, true);
    private final PropertyEntry<Boolean> proofTreeLinearized =
        createBooleanProperty(PROOF_TREE_LINEARIZED, false);
    private final PropertyEntry<Boolean> proofTreeExpandOSSNodes =
        createBooleanProperty(PROOF_TREE_EXPAND_OSS_NODES, false);
    private final PropertyEntry<Boolean> showTacletInfo =
        createBooleanProperty(SHOW_TACLET_INFO, false);
    private final PropertyEntry<Boolean> highlightOrigin =
        createBooleanProperty(HIGHLIGHT_ORIGIN, true);
    private final PropertyEntry<Set<String>> clutterRules =
        createStringSetProperty(CLUTTER_RULES, CLUTTER_RULES_DEFAULT);

    private final PropertyEntry<Set<String>> clutterRuleSets =
        createStringSetProperty(CLUTTER_RULESSETS, CLUTTER_RULESETS_DEFAULT);

    private final PropertyEntry<Boolean> hideInteractiveGoals =
        createBooleanProperty(HIDE_INTERACTIVE_GOALS, false);

    private final PropertyEntry<String> notificationAfterMacro =
        createStringProperty(NOTIFICATION_AFTER_MACRO, NOTIFICATION_UNFOCUSED);

    /**
     * User-definable folder bookmarks.
     *
     * @see #getFolderBookmarks()
     * @see #setFolderBookmarks(List)
     */
    private final PropertyEntry<List<String>> folderBookmarks =
        createStringListProperty(USER_FOLDER_BOOKMARKS, System.getProperty("user.home"));

    //
    private boolean isDarkMode;

    /**
     * The {@link #updateIsDarkMode} call operates on {@code this} while the receiver is still
     * under initialization (EISOP initialization check); safe here because the look-and-feel
     * property entry is initialized as a field above, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    public ViewSettings() {
        super("View");
        updateIsDarkMode();
    }

    private void updateIsDarkMode() {
        isDarkMode = getLookAndFeel().contains("FlatDark")
                || getLookAndFeel().contains("FlatDarcula")
                || getLookAndFeel().contains("FlatMacDarkLaf");
    }

    @Override
    public void readSettings(Configuration props) {
        super.readSettings(props);
        updateIsDarkMode();
    }

    @Override
    public void readSettings(Properties props) {
        super.readSettings(props);
        updateIsDarkMode();
    }

    /**
     * Clutter rules are rules with less priority in the taclet menu
     */
    public Set<String> getClutterRules() {
        return clutterRules.get();
    }

    public PropertyEntry<Set<String>> clutterRules() {
        return clutterRules;
    }

    public PropertyEntry<Set<String>> clutterRuleSets() {
        return this.clutterRuleSets;
    }

    /**
     * Name of rule sets containing clutter rules, which has a minor priority in the taclet menu.
     */
    public Set<String> getClutterRuleSets() {
        return clutterRuleSets.get();
    }

    /**
     * @return the current maxTooltipLines
     */
    public int getMaxTooltipLines() {
        return maxTooltipLines.get();
    }

    /**
     * Sets maxTooltipLines
     *
     * @param b The new value for maxTooltipLines
     */
    public void setMaxTooltipLines(int b) {
        maxTooltipLines.set(b);
    }

    /**
     * returns whether the "load examples" dialog should be shown on startup
     *
     * @return true iff "Load Examples" dialog should be shown
     */
    public boolean getShowLoadExamplesDialog() {
        return showLoadExamplesDialog.get();
    }

    /**
     * Sets whether the "Load Examples" dialog window should be shown on startup
     *
     * @param b indicates whether the "Load Examples" dialog window should be shown on startup or
     *        not
     */
    public void setShowLoadExamplesDialog(boolean b) {
        showLoadExamplesDialog.set(b);
    }

    /**
     * returns whether the Find and VarCond part of Taclets should be pretty-printed with
     * instantiations of schema-variables or not
     *
     * @return true iff the find part should be pretty-printed instantiated
     */
    public boolean getShowWholeTaclet() {
        return showWholeTaclet.get();
    }

    /**
     * Sets whether the Find and VarCond part of Taclets should be pretty-printed with
     * instantiations of schema-variables or not
     *
     * @param b indicates whether the Find and VarCond part of Taclets should be pretty-printed with
     *        instantiations of schema-variables or not
     */
    public void setShowWholeTaclet(boolean b) {
        showWholeTaclet.set(b);
    }

    /**
     * @return the current sizeIndex
     */
    public int sizeIndex() {
        return Math.toIntExact(sizeIndex.get());
    }

    /**
     * Sets FontIndex
     *
     * @param b The new value for SizeIndex
     */
    public void setFontIndex(int b) {
        sizeIndex.set(b);
    }


    /**
     * @return class name of the look and feel to use
     */
    public String getLookAndFeel() {
        return lookAndFeel.get();
    }

    /**
     * Set which look-and-feel to use.
     *
     * @param className class name of the look and feel
     */
    public void setLookAndFeel(String className) {
        lookAndFeel.set(className);
        updateIsDarkMode();
    }

    public boolean isDefaultLookAndFeelDecorated() {
        return defaultLookAndFeelDecorated.get();
    }

    public void setDefaultLookAndFeelDecorated(boolean value) {
        defaultLookAndFeelDecorated.set(value);
    }


    /**
     * When loading a Java file, all other java files in the parent directory are loaded as well.
     * Should there be a notification about this when opening a file?
     *
     * @return whether to show the notification.
     */
    public boolean getNotifyLoadBehaviour() {
        return notifyLoadBehaviour.get();
    }

    /**
     * @param show Whether a notification when opening a file should be shown
     */
    public void setNotifyLoadBehaviour(boolean show) {
        notifyLoadBehaviour.set(show);
    }

    /**
     * @return true iff intermediate proof steps should be hidden
     */
    public boolean getHideIntermediateProofsteps() {
        return hideIntermediateProofsteps.get();
    }

    /**
     * @param hide Whether intermediate proof steps should be hidden
     */
    public void setHideIntermediateProofsteps(boolean hide) {
        hideIntermediateProofsteps.set(hide);
    }

    /**
     * @return true iff non-interactive proof steps should be hidden
     */
    public boolean getHideAutomodeProofsteps() {
        return hideAutomodeProofsteps.get();
    }

    /**
     * @param hide Whether non-interactive proof steps should be hidden
     */
    public void setHideAutomodeProofsteps(boolean hide) {
        hideAutomodeProofsteps.set(hide);
    }

    /**
     * @return true iff closed subtrees should be hidden
     */
    public boolean getHideClosedSubtrees() {
        return hideClosedSubtrees.get();
    }

    /**
     * @param hide Whether closed subtrees should be hidden
     */
    public void setHideClosedSubtrees(boolean hide) {
        hideClosedSubtrees.set(hide);
    }

    public boolean isUsePretty() {
        return usePretty.get();
    }

    public void setUsePretty(boolean usePretty) {
        if (!usePretty) {
            setUseUnicode(false);
        }
        this.usePretty.set(usePretty);
    }

    /**
     * Use Unicode Symbols is only allowed if pretty syntax is used
     *
     * @return setting of "use unicode symbols" (if option "use pretty syntax" is on, return the
     *         value which is
     *         set, if "use pretty syntax" is off, return false)
     */
    public boolean isUseUnicode() {
        if (isUsePretty()) {
            return useUnicode.get();
        } else {
            setUseUnicode(false);
            return false;
        }
    }

    public void setUseUnicode(boolean useUnicode) {
        // unicode requires pretty
        useUnicode = useUnicode && usePretty.get();
        this.useUnicode.set(useUnicode);
    }

    public boolean isUseSyntaxHighlighting() {
        return useSyntaxHighlighting.get();
    }

    public void setUseSyntaxHighlighting(boolean enable) {
        this.useSyntaxHighlighting.set(enable);
    }

    public boolean isHidePackagePrefix() {
        return hidePackagePrefix.get();
    }

    public void setHidePackagePrefix(boolean hide) {
        hidePackagePrefix.set(hide);
    }

    /**
     * Whether to display the confirmation dialog upon exiting the main window.
     */
    public boolean confirmExit() {
        return confirmExit.get();
    }

    /**
     * Set whether to display the confirmation dialog upon exiting the main window.
     */
    public void setConfirmExit(boolean confirmExit) {
        this.confirmExit.set(confirmExit);
    }

    /**
     * Whether to use the classic (pre-2026) taclet instantiation dialog instead of the redesigned
     * one. Provided as a fallback for a migration period; the redesigned dialog is the default.
     */
    public boolean isUseClassicTacletDialog() {
        return useClassicTacletDialog.get();
    }

    /**
     * Set whether to use the classic taclet instantiation dialog instead of the redesigned one.
     */
    public void setUseClassicTacletDialog(boolean b) {
        this.useClassicTacletDialog.set(b);
    }

    public boolean getShowUninstantiatedTaclet() {
        return showUninstantiatedTaclet.get();
    }

    public void setShowUninstantiatedTaclet(boolean b) {
        showUninstantiatedTaclet.set(b);
    }

    /**
     * @return whether heatmaps should be displayed
     */
    public boolean isShowHeatmap() {
        return showHeatmap.get();
    }

    /**
     * Updates heatmap settings (all of the at the same time, so that fireSettingsChanged is called
     * only once.
     *
     * @param showHeatmap true if heatmap on
     * @param heatmapSF true for sequent formulas, false for terms
     * @param heatmapNewest true if newest, false for "up to age"
     * @param maxAgeForHeatmap the maximum age for term or sequent formulas, concerning heatmap
     *        highlighting
     */
    public void setHeatmapOptions(boolean showHeatmap, boolean heatmapSF, boolean heatmapNewest,
            int maxAgeForHeatmap) {
        this.showHeatmap.set(showHeatmap);
        this.heatmapSF.set(heatmapSF);
        this.heatmapNewest.set(heatmapNewest);
        this.maxAgeForHeatmap.set(maxAgeForHeatmap);
    }

    /**
     * @return whether sequent formulas or terms should be highlighted
     */
    public boolean isHeatmapSF() {
        return heatmapSF.get();
    }

    /**
     * @return whether to highlight "newest" or "up to age"
     */
    public boolean isHeatmapNewest() {
        return heatmapNewest.get();
    }

    /**
     * @return the maximum age for term or sequent formulas, concerning heatmap highlighting
     */
    public int getMaxAgeForHeatmap() {
        return maxAgeForHeatmap.get();
    }

    public boolean isHighlightOrigin() {
        return highlightOrigin.get();
    }

    public void setHighlightOrigin(boolean highlightOrigin) {
        this.highlightOrigin.set(highlightOrigin);
    }

    public boolean isShowSequentViewTooltips() {
        return showSequentViewTooltips.get();
    }

    public void setShowSequentViewTooltips(boolean showSequentViewTooltips) {
        this.showSequentViewTooltips.set(showSequentViewTooltips);
    }

    public boolean isShowSourceViewTooltips() {
        return showSourceViewTooltips.get();
    }

    public void setShowSourceViewTooltips(boolean showSourceViewTooltips) {
        this.showSourceViewTooltips.set(showSourceViewTooltips);
    }

    public boolean isShowProofTreeTooltips() {
        return showProofTreeTooltips.get();
    }

    public void setShowProofTreeTooltips(boolean showProofTreeTooltips) {
        this.showProofTreeTooltips.set(showProofTreeTooltips);
    }

    /**
     * @return true iff the proof tree continues the main branch of a split on the indentation
     *         level of its parent
     */
    public boolean isProofTreeLinearized() {
        return proofTreeLinearized.get();
    }

    /**
     * @param linearized whether the proof tree is displayed linearized
     */
    public void setProofTreeLinearized(boolean linearized) {
        proofTreeLinearized.set(linearized);
    }

    /**
     * @return true iff the proof tree displays One Step Simplifier nodes expanded
     */
    public boolean isProofTreeExpandOSSNodes() {
        return proofTreeExpandOSSNodes.get();
    }

    /**
     * @param expand whether the proof tree displays One Step Simplifier nodes expanded
     */
    public void setProofTreeExpandOSSNodes(boolean expand) {
        proofTreeExpandOSSNodes.set(expand);
    }

    /**
     * @return true iff the taclet info is shown below the sequent of an inner node
     */
    public boolean isShowTacletInfo() {
        return showTacletInfo.get();
    }

    /**
     * @param show whether the taclet info is shown below the sequent of an inner node
     */
    public void setShowTacletInfo(boolean show) {
        showTacletInfo.set(show);
    }

    public double getUIFontSizeFactor() {
        return uiFontSizeFactor.get();
    }

    public void setUIFontSizeFactor(double factor) {
        this.uiFontSizeFactor.set(factor);
    }


    public boolean getHideInteractiveGoals() {
        return hideInteractiveGoals.get();
    }

    public void setHideInteractiveGoals(boolean active) {
        hideInteractiveGoals.set(active);
    }

    /**
     * @see #folderBookmarks
     */
    public List<String> getFolderBookmarks() {
        return folderBookmarks.get();
    }

    /**
     * @see #folderBookmarks
     */
    public void setFolderBookmarks(List<String> bm) {
        folderBookmarks.set(bm);
    }

    public String notificationAfterMacro() {
        return notificationAfterMacro.get();
    }

    public void setNotificationAfterMacro(String value) {
        if (value.equals(NOTIFICATION_ALWAYS) || value.equals(NOTIFICATION_UNFOCUSED)
                || value.equals(NOTIFICATION_NEVER)) {
            notificationAfterMacro.set(value);
        } else {
            throw new IllegalStateException("tried to set wrong value for notification setting");
        }
    }

    /// Completely based on heuristics.
    public boolean isDarkMode() {
        return isDarkMode;
    }
}
