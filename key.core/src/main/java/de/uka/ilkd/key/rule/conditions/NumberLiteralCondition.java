/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.rule.VariableConditionAdapter;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.SyntaxElement;
import org.key_project.logic.Term;
import org.key_project.logic.op.sv.SchemaVariable;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Variable condition that checks whether the instantiation of a schema variable is a decimal number
 * literal, i.e. whether the arithmetic meta constructs (such as {@code #add}) can decode it.
 * <p>
 * Usage in a taclet: {@code \varcond(\isNumberLiteral(iz))}. Without this condition a rule like
 * {@code add_literals} also matches non-ground arguments such as {@code Z(2(i))}, where the meta
 * construct cannot compute a value.
 */
@NullMarked
public final class NumberLiteralCondition extends VariableConditionAdapter {

    private final SchemaVariable term;
    private final boolean negation;

    public NumberLiteralCondition(SchemaVariable term, boolean negation) {
        this.term = term;
        this.negation = negation;
    }

    @Override
    public boolean check(@Nullable SchemaVariable var, @Nullable SyntaxElement subst,
            SVInstantiations svInst,
            Services services) {
        if (var != term) {
            return true;
        }
        if (!(subst instanceof Term t)) {
            return false;
        }
        return negation ^ services.getTypeConverter().getIntegerLDT().isNumberLiteral(t);
    }

    @Override
    public String toString() {
        return (negation ? "\\not " : "") + "\\isNumberLiteral(" + term + ")";
    }
}
