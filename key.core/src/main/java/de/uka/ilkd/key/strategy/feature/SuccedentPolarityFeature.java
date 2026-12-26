/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.strategy.feature.findprefix.FindPrefixRestrictionFeature;
import de.uka.ilkd.key.strategy.feature.findprefix.FindPrefixRestrictionFeature.PrefixChecker;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.WeakStableCost;

import org.jspecify.annotations.NullMarked;

/**
 * Returns zero cost if the focus of the rule application has succedent polarity. Returns
 * infinite cost otherwise.
 *
 * <p>
 * The polarity of a formula is determined by {@link PrefixChecker#SUCC_POLARITY}. The polarity
 * of a term is the polarity of the smallest formula that contains the term.
 * </p>
 *
 * <p>
 * The feature is defined for the applications of all rules with a focus.
 * {@link FindPrefixRestrictionFeature} is defined for taclet applications only.
 * </p>
 */
// The result depends only on the formula that contains the focus.
@WeakStableCost
@NullMarked
public final class SuccedentPolarityFeature extends BinaryFeature {
    public static final Feature INSTANCE = new SuccedentPolarityFeature();

    private SuccedentPolarityFeature() {}

    @Override
    protected boolean filter(RuleApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with a focus";
        PosInOccurrence formulaPos = pos;
        while (formulaPos.subTerm().sort() != JavaDLTheory.FORMULA) {
            formulaPos = formulaPos.up();
        }
        return PrefixChecker.SUCC_POLARITY.check(formulaPos);
    }
}
