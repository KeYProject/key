/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.declaration.InterfaceDeclaration;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.VariableConditionAdapter;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.ParsableVariable;
import org.key_project.logic.op.sv.SchemaVariable;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The variable condition that holds if a schema variable is instantiated with a reference to an
 * interface type. The qualifier {@code T} of {@code T.super} is a class or an interface. Only for a
 * class is the receiver of the call the object {@code T.this}.
 */
@NullMarked
public final class IsInterfaceType extends VariableConditionAdapter {

    private final boolean negated;
    private final ParsableVariable var;

    public IsInterfaceType(ParsableVariable var, boolean negation) {
        this.negated = negation;
        this.var = var;
        assert ((ProgramSV) var).sort() == ProgramSVSort.TYPE;
    }

    @Override
    public boolean check(@Nullable SchemaVariable var, @Nullable SyntaxElement instCandidate,
            SVInstantiations instMap,
            Services services) {
        if (var != this.var) {
            return true;
        }
        final boolean isInterface = instCandidate instanceof TypeReference tr
                && java.util.Objects.requireNonNull(tr.getKeYJavaType())
                        .getJavaType() instanceof InterfaceDeclaration;
        return negated != isInterface;
    }

    @Override
    public String toString() {
        return (negated ? "\\not" : "") + "\\isInterface (" + var + ")";
    }
}
