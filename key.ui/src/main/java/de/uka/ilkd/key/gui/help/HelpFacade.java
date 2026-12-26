/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.help;

import java.awt.*;
import java.awt.event.ActionEvent;
import java.awt.event.KeyEvent;
import java.io.IOException;
import java.net.URI;
import java.net.URISyntaxException;
import javax.swing.*;

import de.uka.ilkd.key.gui.actions.KeyAction;
import de.uka.ilkd.key.gui.fonticons.IconFactory;

import org.key_project.ui.util.SwingUtil;

import bibliothek.gui.dock.common.action.CAction;
import bibliothek.gui.dock.common.action.CButton;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * A gate to the KeY documentation system.
 * <p>
 * Provides the facility to open the documentation at press of F1. The opened page is determined
 * context-sensitive by the current focused component and parent components. Specify the URL via
 * {@link HelpInfo}.
 *
 * @author Alexander Weigl
 * @version 1 (10.04.19)
 */
@NullMarked
public class HelpFacade {
    private static final Logger LOGGER = LoggerFactory.getLogger(HelpFacade.class);
    /**
     * System property key for setting the base url of the help system.
     */
    public static final String KEY_HELP_URL = "key.help.url";

    /**
     * @see OpenHelpAction
     */
    public static final KeyAction ACTION_OPEN_HELP = new OpenHelpAction();

    /**
     * The base url of the help system.
     *
     * @see #KEY_HELP_URL
     */
    public static String HELP_BASE_URL = "https://keyproject.github.io/key-docs/";

    static {
        String helpUrl = System.getProperty(KEY_HELP_URL);
        if (helpUrl != null) {
            HELP_BASE_URL = helpUrl;
        }
    }

    private static void openHelpInBrowser(String url) {
        try {
            SwingUtil.browse(new URI(url));
        } catch (IOException | URISyntaxException | UnsupportedOperationException e) {
            LOGGER.warn("Failed to open help in browser", e);
        }
    }

    /**
     * Opens the key documentation website in the default system browser.
     */
    public static void openHelp() {
        openHelpInBrowser(HELP_BASE_URL);
    }

    /**
     * Opens the specified subpage of the KeY documentation website in the default system browser.
     *
     * @param path a valid suffix to the current URI
     */
    public static void openHelp(String path) {
        if (path.startsWith("https://")) {
            openHelpInBrowser(path);
            return;
        }
        if (path.startsWith("/")) {
            path = path.substring(1);
        }
        openHelpInBrowser(HELP_BASE_URL + path);
    }

    /**
     * Tries to find the documentation of the given component and opens it.
     * <p>
     * The documentation is determined by following the parents to the root and checking for
     * {@see HelpInfo} on the classes.
     *
     * @param path
     */
    public static void openHelp(Component path) {
        @Nullable
        Component current = path;
        while (current != null) {
            if (openHelpOfClass(current.getClass())) {
                break;
            } else {
                current = current.getParent();
            }
        }
    }

    /**
     * Opens documentation given for the given class.
     * <p>
     * The class needs to be annotated with {@see HelpInfo}.
     *
     * @param clazz non-null class instance.
     */
    public static boolean openHelpOfClass(Class<?> clazz) {
        HelpInfo help = clazz.getAnnotation(HelpInfo.class);
        if (help != null) {
            openHelpInBrowser(HELP_BASE_URL + help.path());
            return true;
        }
        return false;
    }

    /**
     * Creates a {@link CButton}, that can be add to dockables and opens the given help pages at
     * {@link #HELP_BASE_URL}
     *
     * @param s path to help page
     * @return
     */
    public static CAction createHelpButton(String s) {
        CButton btn = new CButton("Open online help...", IconFactory.HELP.get());
        btn.addActionListener(e -> openHelp(s));
        return btn;
    }

    public static KeyAction createHelpAction(String path) {
        @SuppressWarnings("method.invocation.invalid")
        // the action configures itself in its constructor before it is shown
        class HelpAction extends KeyAction {
            // the action configuration only has an effect once the action is created, which the
            // EISOP initialization check cannot see from this constructor
            @SuppressWarnings("method.invocation.invalid")
            private HelpAction() {
                setName("");
                setIcon(IconFactory.HELP.get());
            }

            @Override
            public void actionPerformed(ActionEvent e) {
                openHelp(path);
            }
        }
        return new HelpAction();
    }

    /*
     * TODO: While a good idea in principle, this only works partially at the moment: The source
     * component of the ActionEvent is always the root pane, which means that always the main docs
     * page is opened.
     */
    private static class OpenHelpAction extends KeyAction {
        private static final long serialVersionUID = 85722762932429493L;

        /**
         * Creates the action opening the help.
         *
         * <p>
         * The action names itself and binds its accelerator while the receiver is still under
         * initialization (EISOP initialization check); the settings only materialize once the
         * action is displayed after construction, suppressed with a scoped key.
         */
        @SuppressWarnings("method.invocation.invalid")
        public OpenHelpAction() {
            setName("Open help");
            setAcceleratorKey(KeyStroke.getKeyStroke(KeyEvent.VK_F1, 0));
            lookupAcceleratorKey();
        }

        @Override
        public void actionPerformed(ActionEvent e) {
            if (e != null && e.getSource() != null) {
                openHelp((JComponent) e.getSource());
            }
        }
    }
}
