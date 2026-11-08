/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature.findprefix;

import java.util.Objects;

import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.logic.op.Junctor;

import org.key_project.logic.op.Operator;
import org.key_project.prover.sequent.PIOPathIterator;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.feature.findprefix.Checker;

import org.jspecify.annotations.NullMarked;

/**
 * Checks, whether the position in occurrence has antecedent/succedent polarity.
 *
 * @author christoph
 */
@NullMarked
class AntecSuccPrefixChecker implements Checker {
    private enum Polarity {
        ANTECEDENT, SUCCEDENT
    }

    // checks, whether the position in occurrence has antecedent polarity
    public static final AntecSuccPrefixChecker ANTE_POLARITY_CHECKER =
        new AntecSuccPrefixChecker(Polarity.ANTECEDENT);

    // checks, whether the position in occurrence has succedent polarity
    public static final AntecSuccPrefixChecker SUCC_POLARITY_CHECKER =
        new AntecSuccPrefixChecker(Polarity.SUCCEDENT);

    private final AntecSuccPrefixChecker.Polarity polarity;


    private AntecSuccPrefixChecker(AntecSuccPrefixChecker.Polarity polarity) {
        this.polarity = polarity;
    }

    private int checkOperator(Operator op, int child, int pol) {
        // compute polarity
        // toggle polarity if find term is subterm of
        if ((op == Junctor.NOT) || // not
                (op == Junctor.IMP && child == 0)) { // left hand side of implication
            pol = pol * -1;
            // do not change polarity if find term is subterm of
        } else if (!((op == Junctor.AND) || // and
                (op == Junctor.OR) || // or
                (op == Junctor.IMP && child != 0) || // right hand side of implication
                (op == IfThenElse.IF_THEN_ELSE && child != 0))) { // then or else part of
            // if-then-else
            pol = 0;
        }
        return pol;
    }

    @Override
    public boolean check(PosInOccurrence pio) {
        int pol = pio.isInAntec() ? -1 : 1;
        if (pio.posInTerm() != null) {
            final PIOPathIterator it = pio.iterator();
            while (pol != 0 && it.next() != -1) {
                pol = checkOperator(Objects.requireNonNull(it.getSubTerm()).op(), it.getChild(),
                    pol);
            }
        }

        return (polarity != Polarity.ANTECEDENT || pol == -1)
                && (polarity != Polarity.SUCCEDENT || pol == 1);
    }
}
