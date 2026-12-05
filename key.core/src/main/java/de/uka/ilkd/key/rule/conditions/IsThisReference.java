/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.reference.SuperReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.VariableConditionAdapter;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.ParsableVariable;
import org.key_project.logic.op.sv.SchemaVariable;


/**
 * This variable condition checks whether a program schema variable is instantiated with a
 * reference to the current instance. Both {@code this} and {@code super} qualify, as a
 * {@code super} reference denotes the same object.
 */
public final class IsThisReference extends VariableConditionAdapter {

    private final boolean negated;
    private final ParsableVariable var;

    public IsThisReference(ParsableVariable var, boolean negation) {
        this.negated = negation;
        this.var = var;
        assert ((ProgramSV) var).sort() == ProgramSVSort.VARIABLE;
    }


    public boolean isNegated() {
        return negated;
    }


    @Override
    public boolean check(SchemaVariable var, SyntaxElement instCandidate, SVInstantiations instMap,
            Services services) {
        if (var != this.var) {
            return true;
        }
        // boolean isThisRef = instMap.getInstantiation(var) instanceof ThisReference;
        boolean isThisRef =
            instCandidate instanceof ThisReference || instCandidate instanceof SuperReference;
        return negated != isThisRef;
    }


    @Override
    public String toString() {
        String prefix = negated ? "\\not" : "";
        return prefix + "\\isThisReference (" + var + ")";
    }
}
