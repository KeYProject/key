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
 * Binary feature that returns zero iff a certain Taclet app has not already been performed.
 * Contrary to <code>NonDuplicateAppFeature</code>, this feature is also able to handle failing
 * meta-constructs correctly (these constructs return equal, but not identical formulas in case of a
 * failure), but is less efficient.
 */
@NullMarked
public class EqNonDuplicateAppFeature extends AbstractNonDuplicateAppFeature {

    public static final Feature INSTANCE = new EqNonDuplicateAppFeature();

    private EqNonDuplicateAppFeature() {}

    @Override
    public boolean filter(@MonotonicNonNull ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> goal, MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";

        if (!app.assumesInstantionsComplete()) {
            return true;
        }

        return noDuplicateFindTaclet(app, pos, (Goal) goal);
    }

    @Override
    protected boolean comparePio(ITacletApp newApp, ITacletApp oldApp,
            PosInOccurrence newPio,
            PosInOccurrence oldPio) {
        return oldPio.eqEquals(newPio);
    }
}
