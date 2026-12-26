/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions;

import java.awt.event.ActionEvent;

import de.uka.ilkd.key.core.KeYSelectionEvent;
import de.uka.ilkd.key.core.KeYSelectionListener;
import de.uka.ilkd.key.gui.HeatmapOptionsDialog;
import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Action for invoking the heatmap options dialog.
 *
 * @author jschiffl
 */
@NullMarked
public class HeatmapSettingsAction extends MainWindowAction {
    private static final long serialVersionUID = -6165100588113899099L;

    private @Nullable HeatmapOptionsDialog dialog;

    /**
     * constructor
     *
     * @param mainWindow the main window of the options dialog
     */
    /**
     * The action-configuration calls, the mediator queries and the listener registration below
     * operate on {@code this} while the receiver is still under initialization (EISOP
     * initialization check); safe here since these configure the local action only, suppressed
     * with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    public HeatmapSettingsAction(MainWindow mainWindow) {
        super(mainWindow);
        setName("Heatmap Options");
        setMenuPath("View.Heatmap");
        setEnabled(getMediator().getSelectedProof() != null);
        setIcon(IconFactory.selectDecProcArrow(MainWindow.TOOLBAR_ICON_SIZE));

        final KeYSelectionListener selListener = new KeYSelectionListener() {
            @Override
            public void selectedNodeChanged(KeYSelectionEvent<Node> e) {
                final Proof proof = getMediator().getSelectedProof();
                setEnabled(proof != null);
            }

            @Override
            // deliberate null event: the listener re-queries the selection model and ignores the
            // event itself
            @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
            public void selectedProofChanged(KeYSelectionEvent<Proof> e) {
                selectedNodeChanged(
                    new KeYSelectionEvent<>(getMediator().getSelectionModel()));
            }
        };
        getMediator().addKeYSelectionListener(selListener);
    }

    @Override
    public void actionPerformed(ActionEvent e) {
        getDialog().setVisible(true);
    }

    private HeatmapOptionsDialog getDialog() {
        if (dialog == null) {
            dialog = new HeatmapOptionsDialog();
        }
        return dialog;
    }
}
