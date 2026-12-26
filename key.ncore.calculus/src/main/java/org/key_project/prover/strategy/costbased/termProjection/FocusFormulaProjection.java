/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.prover.strategy.costbased.termProjection;


import org.key_project.logic.Term;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.WeakStableCost;

import org.jspecify.annotations.NullMarked;

/// Projects a rule application to the sequent formula that contains its find position.
// WeakStable, not Stable: returns the whole find formula (pos.sequentFormula().formula()), i.e.
// it reads above the find subterm -- valid only while that formula is unchanged.
@NullMarked
@WeakStableCost
public class FocusFormulaProjection
        implements ProjectionToTerm {
    public static FocusFormulaProjection create() {
        return new FocusFormulaProjection();
    }

    private FocusFormulaProjection() {}

    @Override
    public Term toTerm(RuleApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mutableState) {
        assert pos != null : "Projection is only applicable to rules with find";

        return pos.sequentFormula().formula();
    }
}
