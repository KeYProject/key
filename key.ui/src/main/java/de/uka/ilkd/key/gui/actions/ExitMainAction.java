/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions;

import java.awt.Desktop;
import java.awt.event.ActionEvent;
import java.awt.event.WindowAdapter;
import java.awt.event.WindowListener;
import java.util.EventObject;
import javax.swing.*;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ViewSettings;

import org.jspecify.annotations.NullMarked;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

@NullMarked
public class ExitMainAction extends MainWindowAction {
    private static final Logger LOGGER = LoggerFactory.getLogger(ExitMainAction.class);

    /**
     * If it is {@code true} the whole application is exited via {@link System#exit(int)}. If it is
     * {@code false} the main window is only closed and the application will be still alive.
     */
    public static final boolean exitSystem = true;

    /**
     *
     */
    private static final long serialVersionUID = 5881706859613947592L;

    /**
     * The action-configuration setters are called on {@code this} while the receiver is still
     * under initialization (EISOP initialization check); safe here, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    public ExitMainAction(MainWindow mainWindow) {
        super(mainWindow);
        setName("Exit");
        setIcon(IconFactory.quit(16));
        setTooltip("Leave KeY.");
    }

    @SuppressWarnings("method.invocation.invalid")
    // the listener is only notified after the action is fully constructed
    public final WindowListener windowListener = new WindowAdapter() {
        @Override
        public void windowClosing(java.awt.event.WindowEvent e) {
            exitMain();
        }
    };

    /**
     * Lets a quit request of the desktop take the path of this action. On macOS these are Cmd+Q
     * and the Quit entries of the application menu and the Dock. Without a handler such a request
     * ends the application at once and nothing is saved. Other platforms close the main window
     * instead and need no handler: nothing is installed there.
     */
    public void installQuitHandler() {
        if (!System.getProperty("os.name", "").startsWith("Mac")
                || !Desktop.isDesktopSupported()
                || !Desktop.getDesktop().isSupported(Desktop.Action.APP_QUIT_HANDLER)) {
            return;
        }
        Desktop.getDesktop().setQuitHandler((event, response) -> {
            final Runnable exit = () -> {
                try {
                    exitMain();
                } finally {
                    // the application is still alive: the exit was not confirmed or failed
                    response.cancelQuit();
                }
            };
            if (SwingUtilities.isEventDispatchThread()) {
                exit.run();
            } else {
                SwingUtilities.invokeLater(exit);
            }
        });
    }

    protected void exitMain() {
        final ViewSettings vs = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        if (vs.confirmExit()) {
            final int option = JOptionPane.showConfirmDialog(mainWindow, "Really Quit?\n", "Exit",
                JOptionPane.YES_NO_OPTION);
            if (option == JOptionPane.YES_OPTION) {
                exitMainWithoutInteraction();
            }
        } else {
            exitMainWithoutInteraction();
        }
    }

    /**
     * makes all GUI settings persistence; this method is also called by the Eclipse integration to
     * store the settings
     */
    public void saveSettings() {
        mainWindow.savePreferences(mainWindow);
        mainWindow.syncPreferences();
    }

    /**
     * <p>
     * This method closes the main window directly without asking the user.
     * </p>
     * <p>
     * This functionality must be available separate for developers because for instance the Eclipse
     * integration has to close the main window when Eclipse is closed.
     * </p>
     */
    public void exitMainWithoutInteraction() {
        mainWindow.getRecentFiles().save();
        getMediator().fireShutDown(new EventObject(this));

        LOGGER.info("Have a nice day.");
        saveSettings();
        if (exitSystem) {
            // weigl: change to 0, so no error is shown in gradle run
            System.exit(0);
        } else {
            mainWindow.setVisible(false);
        }
    }

    @Override
    public void actionPerformed(ActionEvent e) {
        exitMain();
    }

}
