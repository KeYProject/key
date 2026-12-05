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
 * The variable condition that holds if a schema variable is instantiated with an unqualified this
 * or super reference. The proof obligation of an instance method assumes that {@code this} is not
 * null, and an unqualified {@code super} reference denotes the same object. A qualified reference
 * {@code T.this} or {@code T.super} does not satisfy the condition. Its value is a stored enclosing
 * instance. No assumption excludes null for a stored enclosing instance.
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
        boolean isThisRef =
            instCandidate instanceof ThisReference tr && tr.getReferencePrefix() == null
                    || instCandidate instanceof SuperReference sr
                            && sr.getReferencePrefix() == null;
        return negated != isThisRef;
    }


    @Override
    public String toString() {
        String prefix = negated ? "\\not" : "";
        return prefix + "\\isThisReference (" + var + ")";
    }
}
