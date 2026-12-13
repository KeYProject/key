/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.Objects;

import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.UpdateApplication;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.rules.instantiation.AssumesFormulaInstSeq;
import org.key_project.prover.rules.instantiation.AssumesFormulaInstantiation;
import org.key_project.prover.sequent.PIOPathIterator;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.StableCost;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.NullMarked;

/**
 * This feature checks that an equation is not applied to itself. This means that the focus of the
 * rule application must not be one side of an equation that is the instantiation of the first
 * if-formula. If the rule application is admissible, zero is returned.
 */
@NullMarked
@StableCost
public class CheckApplyEqFeature extends BinaryTacletAppFeature {

    public static final Feature INSTANCE = new CheckApplyEqFeature();

    private CheckApplyEqFeature() {}

    @Override
    protected boolean filter(@MonotonicNonNull ITacletApp p_app, PosInOccurrence pos,
            ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Need to know the position of " + "the application of the taclet";

        AssumesFormulaInstantiation ifInst =
            Objects.requireNonNull(p_app.assumesFormulaInstantiations()).head();

        assert ifInst != null : "Need to know the equation the taclet is used with";

        return isNotSelfApplication(pos, ifInst)
        // && equationIsDirected ( ifInst, p_app.constraint() )
        ;
    }

    private boolean isNotSelfApplication(PosInOccurrence pos,
            AssumesFormulaInstantiation assumesInstantiation) {
        if (!(assumesInstantiation instanceof AssumesFormulaInstSeq assumesFormulaInstSeq)
                || assumesInstantiation.getSequentFormula() != pos.sequentFormula()
                || assumesFormulaInstSeq.inAntecedent() != pos.isInAntec()) {
            return true;
        }

        // Position may not be one of the terms compared in
        // the equation

        final PIOPathIterator it = pos.iterator();

        it.next();

        // leading updates are not interesting
        while (Objects.requireNonNull(it.getSubTerm()).op() instanceof UpdateApplication) {
            if (!it.hasNext()) {
                return true;
            }
            it.next();
        }

        if (!(Objects.requireNonNull(it.getSubTerm()).op() instanceof Equality) || !it.hasNext()) {
            return true;
        }

        // we don't allow rewriting in the left term of the equation
        return it.getChild() != 0;
    }

}
