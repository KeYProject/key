/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.nodeviews;

import java.awt.event.MouseEvent;
import javax.swing.*;

import de.uka.ilkd.key.pp.PosInSequent;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Listener for an {@link InnerNodeView}
 * <p>
 * Reacts on mouse events to highlight the selected part of the sequent, and it pops up a menu
 * showing all applicable actions at the highlighted position.
 */
@NullMarked
public class InnerNodeViewListener extends SequentViewListener<InnerNodeView> {

    /**
     * The menu shown on a mouse click in an {@link InnerNodeView}. Provides extension points and
     * "copy to clipboard" functionality.
     */
    private static class InnerNodeViewMenu extends SequentViewMenu<InnerNodeView> {
        // the menu items are added to the freshly created menu, which the EISOP initialization
        // check cannot see from this constructor
        @SuppressWarnings("method.invocation.invalid")
        InnerNodeViewMenu(InnerNodeView sequentView, PosInSequent pos) {
            super(sequentView, pos);
            addExtensionMenu();
            addSeparator();
            addClipboardItem();
        }
    }

    /**
     * The menu shown on a mouse click.
     */
    private @Nullable JMenu menu;

    /**
     * Creates a new listener.
     *
     * @param innerNodeView an {@code InnerNodeView}.
     */
    InnerNodeViewListener(final InnerNodeView innerNodeView) {
        super(innerNodeView);
    }

    @Override
    public void mouseClicked(MouseEvent me) {
        if (Math.abs(System.currentTimeMillis() - getLastPopupCloseTime()) >= POPUP_DELAY) {
            PosInSequent mousePos = getSequentView().getPosInSequent(me.getPoint());
            if (mousePos != null) {
                if (!me.isShiftDown() && !me.isControlDown()
                        && SwingUtilities.isLeftMouseButton(me)) {
                    menu = new InnerNodeViewMenu(this.getSequentView(), mousePos);
                    showPopup(me, menu);
                }
            } else {
                hideMenu(menu);
                getSequentView().highlight(me.getPoint());
            }
        } else {
            getSequentView().highlight(me.getPoint());
        }
    }

    @Override
    public void mouseExited(MouseEvent me) {
    }

    @Override
    public void mousePressed(MouseEvent e) {
    }

    @Override
    public void mouseReleased(MouseEvent e) {
    }

    @Override
    public void mouseEntered(MouseEvent e) {
    }
}
