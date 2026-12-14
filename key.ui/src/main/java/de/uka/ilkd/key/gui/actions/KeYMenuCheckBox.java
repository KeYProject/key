/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions;

import java.awt.event.ActionEvent;
import javax.swing.JCheckBoxMenuItem;

import de.uka.ilkd.key.gui.MainWindow;

import org.jspecify.annotations.NullMarked;

/**
 * This class can be used for adding Checkboxes to the menu.
 *
 * @author Kai Wallisch <kai.wallisch@ira.uka.de>
 */
@NullMarked
public abstract class KeYMenuCheckBox extends JCheckBoxMenuItem {

    /**
     *
     */
    private static final long serialVersionUID = -4156054085757784178L;
    protected final MainWindowAction mainWindowAction;

    /*
     * If this constructor is used, default selected state for the CheckBox is false.
     */
    KeYMenuCheckBox(MainWindow mainWindow, String label) {
        this(mainWindow, label, false);
    }

    /**
     * The {@code setAction} call below operates on {@code this} while the receiver is still under
     * initialization (EISOP initialization check); safe here since the action field is assigned
     * just above and the resulting menu item is only rendered after construction completes,
     * suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:method.invocation.invalid")
    KeYMenuCheckBox(MainWindow mainWindow, String label, boolean selectedState) {
        super("", selectedState);
        final KeYMenuCheckBox checkBox = this;
        mainWindowAction = new MainWindowAction(mainWindow) {
            /**
             *
             */
            private static final long serialVersionUID = -8553172978879292800L;

            @Override
            // the action only fires after the menu item is fully constructed, which the EISOP
            // initialization check cannot see from this constructor
            @SuppressWarnings("argument.type.incompatible")
            public void actionPerformed(ActionEvent ae) {
                handleClickEvent();
                mainWindow.savePreferences(checkBox);
            }
        };
        mainWindowAction.setName(label);
        setAction(mainWindowAction);
    }

    public void setTooltip(String s) {
        mainWindowAction.setTooltip(s);
    }

    /*
     * Make sure getState() does the same as isSelected().
     */
    @Override
    public boolean getState() {
        return isSelected();
    }

    /*
     * Make sure setState(boolean) does the same as setSelected(boolean).
     */
    @Override
    public void setState(boolean b) {
        setSelected(b);
    }

    public abstract void handleClickEvent();
}
