/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions;

import java.awt.event.ActionEvent;
import java.awt.event.InputEvent;
import java.awt.event.KeyEvent;
import javax.swing.Icon;
import javax.swing.KeyStroke;

import de.uka.ilkd.key.control.AutoModeListener;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.core.KeYSelectionEvent;
import de.uka.ilkd.key.core.KeYSelectionListener;
import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.actions.useractions.AutoModeUserAction;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.proof.*;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class AutoModeAction extends MainWindowAction {

    private static final KeyStroke START_KEY =
        KeyStroke.getKeyStroke(KeyEvent.VK_SPACE, InputEvent.CTRL_DOWN_MASK);
    private static final KeyStroke STOP_KEY = KeyStroke.getKeyStroke(KeyEvent.VK_ESCAPE, 0);
    private static final long serialVersionUID = -7702898691162947994L;
    // Stop icon has some extra space to have the same dimension as the auto button
    private static final Icon STOP_ICON =
        IconFactory.iconWithOverlay(IconFactory.autoModeStopLogo(MainWindow.TOOLBAR_ICON_SIZE), "");

    private @Nullable Proof associatedProof;

    // the listener only fires after construction completes, which the EISOP initialization check
    // cannot see from this field initializer
    @SuppressWarnings("method.invocation.invalid")
    private final ProofTreeListener ptl = new ProofTreeAdapter() {

        @Override
        public void proofStructureChanged(ProofTreeEvent e) {
            if (e.getSource() == associatedProof) {
                enable();
            }
        }

        @Override
        public void proofClosed(ProofTreeEvent e) {
            if (e.getSource() == associatedProof) {
                enable();
            }
        }

        @Override
        public void proofGoalsAdded(ProofTreeEvent e) {
            Proof p = e.getSource();
            ImmutableList<Goal> newGoals = e.getGoals();
            // Check for a closed goal ...
            if ((newGoals.size() == 0) && (!p.closed())) {
                // No new goals have been generated ...
                mainWindow.setStatusLine("1 goal closed, " + p.openGoals().size() + " remaining");
            }
        }
    };

    public AutoModeAction(MainWindow mainWindow) {
        this(mainWindow, IconFactory.automationWithOverlay(MainWindow.TOOLBAR_ICON_SIZE, ""));
    }

    /**
     * The action-configuration calls, the mediator queries and the listener registrations below
     * operate on {@code this} while the receiver is still under initialization (EISOP
     * initialization check); safe here since these configure the local action only and the
     * registered listeners and the proof-control only react to later events, suppressed with a
     * scoped key.
     */
    @SuppressWarnings("nullness:method.invocation.invalid")
    public AutoModeAction(MainWindow mainWindow, Icon startIcon) {
        super(mainWindow);
        associatedProof = getMediator().getSelectedProof();
        putValue("hideActionText", Boolean.TRUE);
        setName(getStartCommand());
        setTooltip(MainWindow.AUTO_MODE_TEXT);
        setIcon(startIcon);

        enable();

        if (associatedProof != null && !associatedProof.containsProofTreeListener(ptl)) {
            associatedProof.addProofTreeListener(ptl);
        }

        getMediator().addKeYSelectionListener(new KeYSelectionListener() {
            /** focused node has changed */
            public void selectedNodeChanged(KeYSelectionEvent<Node> e) {
            }

            /**
             * the selected proof has changed. Enable or disable action depending on whether a proof
             * is
             * available or not
             */
            public void selectedProofChanged(KeYSelectionEvent<Proof> e) {
                if (associatedProof != null) {
                    associatedProof.removeProofTreeListener(ptl);
                }

                associatedProof = e.getSource().getSelectedProof();
                enable();

                if (associatedProof != null) {
                    associatedProof.addProofTreeListener(ptl);
                }
            }
        });

        // This method delegates the request only to the UserInterfaceControl which implements the
        // functionality.
        // No functionality is allowed in this method body!
        getMediator().getUI().getProofControl().addAutoModeListener(new AutoModeListener() {

            /**
             * invoked if automatic execution has started
             */
            public void autoModeStarted(ProofEvent e) {
                if (associatedProof != null) {
                    associatedProof.removeProofTreeListener(ptl);
                }
                putValue(NAME, "Stop");
                putValue(SMALL_ICON, STOP_ICON);
                putValue(ACCELERATOR_KEY, STOP_KEY);
                enable();
            }

            /**
             * invoked if automatic execution has stopped
             */
            public void autoModeStopped(ProofEvent e) {
                // bind the field to a local: the refinement is lost at {@code getSource()}
                Proof currentProof = associatedProof;
                if (currentProof != null && currentProof == e.getSource()
                        && !currentProof.containsProofTreeListener(ptl)) {
                    currentProof.addProofTreeListener(ptl);
                }
                putValue(NAME, getStartCommand());
                putValue(SMALL_ICON, startIcon);
                putValue(ACCELERATOR_KEY, START_KEY);
                enable();
            }

        });

    }

    public void enable() {
        setEnabled(associatedProof != null && !associatedProof.closed());
    }

    private String getStartCommand() {
        Node root = associatedProof != null ? associatedProof.root() : null;
        if (root != null && !root.leaf()) {
            return "Continue";
        } else {
            return "Start";
        }
    }

    public void actionPerformed(ActionEvent e) {
        // Unfortunately, when clicking the button twice
        // (very fast), the glasspane won't be quick
        // enough to catch the second event. Therefore
        // we make a second check (which is a %%%HACK)
        if (!getMediator().isInAutoMode()) {
            KeYMediator r = getMediator();
            Proof proof = r.getSelectedProof();
            // {@code getSelectedProof()} may be {@code null} (no proof loaded); the proof control
            // rejects a {@code null} proof anyway, so skip the auto-mode start.
            if (proof != null && r.getUI().getProofControl().isAutoModeSupported(proof)) {
                // This method delegates the request only to the UserInterfaceControl which
                // implements the functionality.
                // No functionality is allowed in this method body!
                new AutoModeUserAction(r, proof).actionPerformed(e);
            }
        } else {
            // this interface is no longer used (MU)
            // getMediator().interrupted(e);
            // This method delegates the request only to the UserInterfaceControl which implements
            // the functionality.
            // No functionality is allowed in this method body!
            setEnabled(false);
            getMediator().getUI().getProofControl().stopAutoMode();
        }
    }

    @Override
    public String toString() {
        return "Full Automation";
    }
}
