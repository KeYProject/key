/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.feature.Feature;

import org.jspecify.annotations.NullMarked;

import static de.uka.ilkd.key.logic.equality.IrrelevantTermLabelsProperty.IRRELEVANT_TERM_LABELS_PROPERTY;

/**
 * Binary feature that returns zero iff a certain Taclet app has not already been performed
 */
@NullMarked
public class NonDuplicateAppModPositionFeature extends NonDuplicateAppFeature {

    public static final Feature INSTANCE = new NonDuplicateAppModPositionFeature();

    @Override
    protected boolean comparePio(ITacletApp newApp, ITacletApp oldApp,
            PosInOccurrence newPio,
            PosInOccurrence oldPio) {
        final JTerm newFocus = (JTerm) newPio.subTerm();
        final JTerm oldFocus = (JTerm) oldPio.subTerm();
        if (!newFocus.equalsModProperty(oldFocus, IRRELEVANT_TERM_LABELS_PROPERTY)) {
            return false;
        }

        if (newFocus.isRigid()) {
            return true;
        }

        // compare the update terms modulo term labels: labels carry history (e.g. origin), and a
        // duplicate check that is sensitive to them misses semantically equal applications
        return equalUpdateContext(((SVInstantiations) oldApp.instantiations()).getUpdateContext(),
            ((SVInstantiations) newApp.instantiations()).getUpdateContext());
    }
}
