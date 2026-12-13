/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import de.uka.ilkd.key.proof.Goal;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.Feature;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.NullMarked;


/**
 * Binary feature that returns zero iff a certain Taclet app has not already been performed
 */
@NullMarked
public class NonDuplicateAppFeature extends AbstractNonDuplicateAppFeature {

    public static final Feature INSTANCE = new NonDuplicateAppFeature();

    @Override
    public boolean filter(@MonotonicNonNull ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> goal, MutableState mState) {
        if (!app.assumesInstantionsComplete()) {
            return true;
        }

        return noDuplicateFindTaclet(app, pos, (Goal) goal);
    }

    @Override
    protected boolean comparePio(ITacletApp newApp, ITacletApp oldApp,
            PosInOccurrence newPio, PosInOccurrence oldPio) {
        return oldPio.equals(newPio);
    }
}
