/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.settings;

import java.awt.event.ActionEvent;
import java.io.File;
import java.io.FileReader;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.util.*;
import javax.swing.*;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.actions.MainWindowAction;
import de.uka.ilkd.key.gui.colors.ColorSettingsProvider;
import de.uka.ilkd.key.gui.extension.ExtensionManager;
import de.uka.ilkd.key.gui.extension.impl.KeYGuiExtensionFacade;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.gui.keyshortcuts.ShortcutSettings;
import de.uka.ilkd.key.gui.smt.settings.SMTSettingsProvider;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.*;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * @author Alexander Weigl
 * @version 1 (08.04.19)
 */
@NullMarked
public class SettingsManager {
    private static final Logger LOGGER = LoggerFactory.getLogger(SettingsManager.class);

    public static final ExtensionManager EXTENSION_MANAGER = new ExtensionManager();
    public static final SettingsProvider SMT_SETTINGS = new SMTSettingsProvider();
    public static final TacletOptionsSettings TACLET_OPTIONS_SETTINGS = new TacletOptionsSettings();
    public static final ShortcutSettings SHORTCUT_SETTINGS = new ShortcutSettings();
    public static final StandardUISettings STANDARD_UI_SETTINGS = new StandardUISettings();
    public static final ColorSettingsProvider COLOR_SETTINGS = new ColorSettingsProvider();
    public static final FeatureSettingsPanel FEATURE_SETTINGS_PANEL = new FeatureSettingsPanel();
    public static final ParallelProverSettingsProvider PARALLEL_PROVER_SETTINGS =
        new ParallelProverSettingsProvider();

    private static @Nullable SettingsManager INSTANCE;
    private final List<SettingsProvider> settingsProviders = new LinkedList<>();

    static SettingsManager createWithExtensions() {
        SettingsManager sm = new SettingsManager();
        KeYGuiExtensionFacade.getSettingsProvider()
                .forEach(it -> sm.settingsProviders.add(it.getSettings()));
        return sm;
    }

    public static SettingsManager getInstance() {
        if (INSTANCE == null) {
            INSTANCE = createWithExtensions();
            INSTANCE.add(STANDARD_UI_SETTINGS);
            // INSTANCE.add(SHORTCUT_SETTINGS);
            INSTANCE.add(SMT_SETTINGS);
            INSTANCE.add(EXTENSION_MANAGER);
            INSTANCE.add(TACLET_OPTIONS_SETTINGS);
            // INSTANCE.add(COLOR_SETTINGS);
            INSTANCE.add(FEATURE_SETTINGS_PANEL);
            INSTANCE.add(PARALLEL_PROVER_SETTINGS);
        }
        return INSTANCE;
    }

    public static ProofDependentSMTSettings getSmtPdSettings(MainWindow window) {
        Proof proof = window.getMediator().getSelectedProof();
        ProofDependentSMTSettings pdSettings;
        if (proof == null) {
            return ProofSettings.DEFAULT_SETTINGS.getSMTSettings();
        } else {
            return proof.getSettings().getSMTSettings();
        }
    }

    /**
     * Applies the SMT settings edited by the user to the selected proof and to the default
     * settings, which are saved. The default settings take over the edited values only: the other
     * values of the proof may come from its problem file.
     *
     * @param window the main window
     * @param edited an edited copy of {@link #getSmtPdSettings(MainWindow)}
     */
    public static void applySmtPdSettings(MainWindow window, ProofDependentSMTSettings edited) {
        final ProofDependentSMTSettings current = getSmtPdSettings(window);
        ProofSettings.DEFAULT_SETTINGS.getSMTSettings().copyChanges(current, edited);
        current.copy(edited);
    }

    public static NewSMTTranslationSettings getNewSmtSettings(MainWindow window) {
        Proof proof = window.getMediator().getSelectedProof();
        ProofDependentSMTSettings pdSettings;
        if (proof == null) {
            return ProofSettings.DEFAULT_SETTINGS.getNewSMTSettings();
        } else {
            return proof.getSettings().getNewSMTSettings();
        }
    }

    public static ProofIndependentSMTSettings getSmtPiSettings() {
        return ProofIndependentSettings.DEFAULT_INSTANCE.getSMTSettings();
    }

    public static ChoiceSettings getChoiceSettings(MainWindow window) {
        var selectedProof = window.getMediator().getSelectedProof();
        if (null != selectedProof) {
            ChoiceSettings settings = new ChoiceSettings();
            settings.setDefaultChoices(
                selectedProof.getSettings().getChoiceSettings().getDefaultChoices());
            var cat = selectedProof.getSettings().getChoiceSettings().getCategory2Choices();
            if (cat.isEmpty()) {
                cat = ProofSettings.DEFAULT_SETTINGS.getChoiceSettings().getCategory2Choices();
            }
            settings.setChoiceCategories(new TreeMap<>(cat));
            return settings;
        } else {
            return ProofSettings.DEFAULT_SETTINGS.getChoiceSettings();
        }
    }

    public static Properties loadProperties(File settingsFile) {
        Properties props = new Properties();
        if (settingsFile.exists()) {
            try (FileReader reader = new FileReader(settingsFile, StandardCharsets.UTF_8)) {
                props.load(reader);
            } catch (IOException e) {
                LOGGER.warn("Failed to load settings", e);
            }
        }
        return props;
    }

    public void showSettingsDialog(MainWindow mainWindow) {
        SettingsDialog dialog = createDialog(mainWindow);
        dialog.setVisible(true);
    }

    private SettingsDialog createDialog(MainWindow mainWindow) {
        settingsProviders.sort(Comparator.comparingInt(SettingsProvider::getPriorityOfSettings));
        initializeProviders(settingsProviders, mainWindow);

        SettingsDialog dialog = new SettingsDialog(mainWindow);
        dialog.setSettingsProvider(settingsProviders);
        dialog.setDefaultCloseOperation(WindowConstants.DISPOSE_ON_CLOSE);
        dialog.setIconImage(IconFactory.keyLogo());
        dialog.setLocationRelativeTo(mainWindow);
        return dialog;
    }

    /**
     * ensures that every given setting provider can update its model based on the current
     * mainWindow. This also includes the children of the settings.
     *
     * @param providers
     * @param mainWindow
     */
    private void initializeProviders(List<SettingsProvider> providers, MainWindow mainWindow) {
        providers.forEach(it -> it.getPanel(mainWindow));
        providers.forEach(it -> initializeProviders(it.getChildren(), mainWindow));
    }

    public void showSettingsDialog(MainWindow mainWindow, SettingsProvider selectedPanel) {
        SettingsDialog dialog = createDialog(mainWindow);
        dialog.getUi().selectPanel(selectedPanel);
        dialog.setVisible(true);
    }

    public boolean add(SettingsProvider settingsProvider) {
        return settingsProviders.add(settingsProvider);
    }

    public boolean remove(SettingsProvider o) {
        return settingsProviders.remove(o);
    }

    public static class ShowSettingsAction extends MainWindowAction {
        /**
         * Creates the show-settings action.
         *
         * <p>
         * The action sets its name and icon while the receiver is still under initialization
         * (EISOP initialization check); both only materialize once the action is displayed after
         * construction, suppressed with a scoped key.
         */
        @SuppressWarnings("nullness:method.invocation.invalid")
        public ShowSettingsAction(MainWindow mainWindow) {
            super(mainWindow);
            setName("Settings");
            setIcon(IconFactory.editFile(16));
        }

        @Override
        public void actionPerformed(ActionEvent e) {
            getInstance().showSettingsDialog(mainWindow);
        }
    }

    public static Action getActionShowSettings(MainWindow window) {
        return new ShowSettingsAction(window);
    }
}
