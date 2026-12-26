/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

/**
 * Unboxes a wrapper condition of a {@code for} loop ({@code Boolean}) to its primitive
 * {@code value} field before loop lowering.
 */
@TransformerMeta(name = "#unboxForCondition")
public final class UnboxForCondition extends ProgramTransformer {

    /**
     * Creates the meta construct.
     *
     * @param forLoop schema variable standing for the for loop
     */
    public UnboxForCondition(SchemaVariable forLoop) {
        super("#unboxForCondition", (ProgramSV) forLoop);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        return new ProgramElement[] { UnboxLoopCondition.unboxLoopCondition(pe, services, insts) };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
