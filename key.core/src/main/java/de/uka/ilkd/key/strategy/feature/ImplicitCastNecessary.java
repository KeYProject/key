/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;


import de.uka.ilkd.key.logic.util.TermHelper;

import org.key_project.logic.sort.Sort;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

import org.jspecify.annotations.NullMarked;

@NullMarked
public class ImplicitCastNecessary extends BinaryFeature {

    private final ProjectionToTerm projection;

    private ImplicitCastNecessary(ProjectionToTerm projection) {
        this.projection = projection;
    }

    @Override
    protected boolean filter(RuleApp app, PosInOccurrence pos,
            ProofGoal<?> goal, MutableState mState) {
        assert pos != null && pos.depth() >= 1;

        int subPos = pos.getIndex();

        final Sort maxSort = TermHelper.getMaxSort(pos.up().subTerm(), subPos);
        return java.util.Objects.requireNonNull(projection.toTerm(app, pos, goal, mState)).sort()
                .extendsTrans(maxSort);
    }

    public static Feature create(ProjectionToTerm s1) {
        return new ImplicitCastNecessary(s1);
    }

}
