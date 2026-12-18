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
 * Returns zero cost if the find term is a limited observer term and a taclet has limited the
 * unlimited observer with the subterms of the find term on the branch (see
 * {@link ObserverDefinition#isLimitTacletApplied}). Returns infinite cost otherwise.
 */
// The result depends on the applied rules.
@VolatileCost
public final class ObserverLimitedByTacletFeature extends BinaryTacletAppFeature {
    public static final Feature INSTANCE = new ObserverLimitedByTacletFeature();

    private ObserverLimitedByTacletFeature() {}

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";
        final JTerm focus = (JTerm) pos.subTerm();
        final ObserverDefinition definition = ObserverDefinition.ofLimited(focus, (Goal) goal);
        return definition != null && definition.isLimitTacletApplied(focus, (Goal) goal);
    }
}
