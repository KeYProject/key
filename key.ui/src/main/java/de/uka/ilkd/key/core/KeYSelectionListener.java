/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.core;


import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;

import org.jspecify.annotations.NullMarked;

/**
 * The KeYSelectionListener is notified if the proof or the node the user works with has changed.
 */
@NullMarked
public interface KeYSelectionListener {

    /**
     * focused node has changed.
     * <p>
     * Do not modify the list of selection listeners in this callback!
     * </p>
     *
     * @param e event with details about the new selection
     */
    default void selectedNodeChanged(KeYSelectionEvent<Node> e) {

    }

    /**
     * the selected proof has changed (e.g. a new proof has been loaded or selected in the UI)
     * <p>
     * Do not modify the list of selection listeners in this callback!
     * </p>
     *
     * @param e event with details about the new selection
     */
    default void selectedProofChanged(KeYSelectionEvent<Proof> e) {

    }

}
