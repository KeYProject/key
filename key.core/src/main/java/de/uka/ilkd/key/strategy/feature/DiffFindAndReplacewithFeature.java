/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.RewriteTaclet;
import de.uka.ilkd.key.rule.tacletbuilder.RewriteTacletGoalTemplate;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.StableCost;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.NullMarked;

import static de.uka.ilkd.key.logic.equality.IrrelevantTermLabelsProperty.IRRELEVANT_TERM_LABELS_PROPERTY;

/**
 * Binary feature that returns zero iff the replacewith- and find-parts of a Taclet are matched to
 * different terms.
 */
// Stable: compares the find term against the taclet's replacewith template, both fixed for a given
// rule application.
@NullMarked
@StableCost
public class DiffFindAndReplacewithFeature extends BinaryTacletAppFeature {

    /** the single instance of this feature */
    public static final Feature INSTANCE = new DiffFindAndReplacewithFeature();

    private DiffFindAndReplacewithFeature() {}

    @Override
    protected boolean filter(@MonotonicNonNull ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null && app.rule() instanceof RewriteTaclet
                : "Feature is only applicable to rewrite taclets";

        for (TacletGoalTemplate template : app.taclet().goalTemplates()) {
            if (template instanceof RewriteTacletGoalTemplate rwTGT) {
                final JTerm replaceWith = rwTGT.replaceWith();
                if (replaceWith.equalsModProperty(pos.subTerm(),
                    IRRELEVANT_TERM_LABELS_PROPERTY)) {
                    return false;
                }
            }
        }
        return true;
    }
}
