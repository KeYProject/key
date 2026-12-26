/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions.useractions;

import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.proof.Proof;

import org.jspecify.annotations.NonNull;

/**
 * User action to start auto mode (automatic proof search).
 *
 * @author Arne Keller
 */
public class AutoModeUserAction extends ProofModifyingUserAction {

    /**
     * Construct a new auto mode user action.
     *
     * @param mediator mediator
     * @param proof selected proof
     */
    public AutoModeUserAction(@NonNull KeYMediator mediator, @NonNull Proof proof) {
        super(mediator, proof);
    }

    @Override
    public @NonNull String name() {
        return "Strategy: Auto Mode";
    }

    @Override
    protected void apply() {
        mediator.getUI().getProofControl().startAutoMode(proof, proof.openEnabledGoals());
    }
}
