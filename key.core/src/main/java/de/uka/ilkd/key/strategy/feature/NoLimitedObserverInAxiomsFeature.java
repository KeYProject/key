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
import org.key_project.prover.strategy.costbased.feature.VolatileCost;

/**
 * Returns zero cost if the find term is a limited observer, the axioms of the observer contain
 * no limited observer, and no taclet has limited the unlimited observer on the branch. Returns
 * infinite cost otherwise.
 *
 * <p>
 * Example: the axioms of a recursive invariant contain the limited invariant. The cost for the
 * limited invariant is infinite.
 * </p>
 */
// The result depends on the applied rules.
@VolatileCost
public final class NoLimitedObserverInAxiomsFeature extends BinaryTacletAppFeature {
    public static final Feature INSTANCE = new NoLimitedObserverInAxiomsFeature();

    private NoLimitedObserverInAxiomsFeature() {}

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";
        final ObserverDefinition definition = ObserverDefinitionRelevantFeature
                .definitionOfLimited((JTerm) pos.subTerm(), (Goal) goal);
        return definition != null && !definition.containsLimitedObserver();
    }
}
