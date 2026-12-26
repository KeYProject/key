/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.Objects;

import de.uka.ilkd.key.logic.op.UpdateApplication;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.sequent.PIOPathIterator;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.StableCost;

import org.jspecify.annotations.NullMarked;

/**
 * Feature for investigating whether the focus of a rule application is a top-level formula of the
 * antecedent, of the succedent, or, for the {@code ANTEC_OR_SUCC_WITH_UPDATE} variant, of either.
 * The {@code …_UPDATE}
 * variants also accept a focus that sits below a prefix of update applications only.
 */
@NullMarked
@StableCost
public final class TopLevelFindFeature extends BinaryTacletAppFeature {

    /** Whether a focus below a pure update prefix still counts as top-level. */
    private enum Update {
        WITHOUT, ALLOW
    }

    /** Which side(s) of the sequent the focus must be on. */
    private enum Side {
        ANTEC_OR_SUCC, ANTEC, SUCC
    }

    public final static Feature ANTEC = new TopLevelFindFeature(Update.WITHOUT, Side.ANTEC);

    public final static Feature SUCC = new TopLevelFindFeature(Update.WITHOUT, Side.SUCC);

    public final static Feature ANTEC_OR_SUCC_WITH_UPDATE =
        new TopLevelFindFeature(Update.ALLOW, Side.ANTEC_OR_SUCC);

    public final static Feature ANTEC_WITH_UPDATE =
        new TopLevelFindFeature(Update.ALLOW, Side.ANTEC);

    public final static Feature SUCC_WITH_UPDATE = new TopLevelFindFeature(Update.ALLOW, Side.SUCC);

    private final Update update;
    private final Side side;

    private TopLevelFindFeature(Update update, Side side) {
        this.update = update;
        this.side = side;
    }

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";
        return atTopLevel(pos) && matchesSide(pos);
    }

    private boolean atTopLevel(PosInOccurrence pos) {
        if (pos.isTopLevel()) {
            return true;
        }
        if (update == Update.WITHOUT) {
            return false;
        }
        // ALLOW: accept iff everything above the focus is an update application
        final PIOPathIterator it = pos.iterator();
        while (it.next() != -1) {
            if (!(Objects.requireNonNull(it.getSubTerm()).op() instanceof UpdateApplication)) {
                return false;
            }
        }
        return true;
    }

    private boolean matchesSide(PosInOccurrence pos) {
        return switch (side) {
            case ANTEC_OR_SUCC -> true;
            case ANTEC -> pos.isInAntec();
            case SUCC -> !pos.isInAntec();
        };
    }
}
