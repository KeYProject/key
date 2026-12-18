/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.Goal;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.StableCost;

/**
 * Returns zero cost if the find term is the limited counterpart of a recursive observer (see
 * {@link ObserverDefinition#isRecursive()}). Returns infinite cost otherwise.
 */
// The result depends only on the operator of the find term and on the taclets of the proof.
@StableCost
public final class RecursiveObserverFeature extends BinaryTacletAppFeature {
    public static final Feature INSTANCE = new RecursiveObserverFeature();

    private RecursiveObserverFeature() {}

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";
        final ObserverDefinition definition =
            ObserverDefinition.ofLimited((JTerm) pos.subTerm(), (Goal) goal);
        return definition != null && definition.isRecursive();
    }
}
