/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions;

import java.awt.event.ActionEvent;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.settings.SettingsManager;

import org.jspecify.annotations.NullMarked;

@NullMarked
public class ToolTipOptionsAction extends MainWindowAction {

    /**
     *
     */
    private static final long serialVersionUID = -360744615149278733L;

    /**
     * The action-configuration setter is called on {@code this} while the receiver is still under
     * initialization (EISOP initialization check); safe here, suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:method.invocation.invalid")
    public ToolTipOptionsAction(MainWindow mainWindow) {
        super(mainWindow);
        setName("ToolTip Options");
    }

    @Override
    public void actionPerformed(ActionEvent e) {
        SettingsManager.getInstance().showSettingsDialog(mainWindow,
            SettingsManager.STANDARD_UI_SETTINGS);
    }
}
