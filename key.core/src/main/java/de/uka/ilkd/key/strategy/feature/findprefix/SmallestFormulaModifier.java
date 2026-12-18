/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature.findprefix;

import de.uka.ilkd.key.ldt.JavaDLTheory;

import org.key_project.prover.sequent.PosInOccurrence;

/**
 * If the find term is not a formula, then change the position (on which the checkers are
 * applied) to the smallest formula that contains the find term.
 */
public class SmallestFormulaModifier implements Modifier {
    @Override
    public PosInOccurrence modifyPosition(PosInOccurrence pos) {
        PosInOccurrence formulaPos = pos;
        while (formulaPos.subTerm().sort() != JavaDLTheory.FORMULA) {
            formulaPos = formulaPos.up();
        }
        return formulaPos;
    }
}
