/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Objects;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Label;
import de.uka.ilkd.key.java.ast.NonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.statement.Break;
import de.uka.ilkd.key.java.ast.statement.LabeledStatement;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This class performs a labeled break. This means <code>
 *  l1:l2:{l3:{l4:{break l3;}} ...}
 * </code> becomes <code>
 *  l1:l2:{...}
 * </code>
 */
@TransformerMeta(name = "#doBreak")
@NullMarked
public class DoBreak extends ProgramTransformer {

    /**
     * creates a do-break ProgramTransformer
     *
     * @param labeledBreak the LabeledStatement contained by the meta construct
     */
    public DoBreak(LabeledStatement labeledBreak) {
        super("#doBreak", labeledBreak);
    }

    /**
     * a helper method to perform the symbolic execution of the doBreak metaconstruct.
     *
     * @param block the NonTerminalProgramElement to go through and look for the label
     * @param breakLabel the Label the break statement marked
     */
    private @Nullable ProgramElement doBreak(NonTerminalProgramElement block,
            @Nullable Label breakLabel, Break b) {

        if (block instanceof LabeledStatement) {
            // we enter a labeled block so we have to check the label
            Label blockLabel = ((LabeledStatement) block).getLabel();
            if (blockLabel.equals(breakLabel)) {
                // skip this block
                return KeYJavaASTFactory.block();
            } else {
                // we assume that the doBreak is only applied in case
                // of success. That is why we create a new
                // LabeledBlock here and why we assume that the body
                // of this LabeledStatement is a NonTerminalProgramElement
                return b;
            }
        }
        return null;
    }

    /**
     * performs the program transformation needed for symbolic program transformation
     *
     * @param services the Services with all necessary information about the java programs
     * @return the transformated program
     */
    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        // get label of break
        // ContextInstantiationEntry ctx = insts.getContextInstantiation();
        // Break breakStmnt = (Break) PosInProgram.
        // getProgramAt(ctx.prefix(), pe);
        LabeledStatement lst = (LabeledStatement) pe;
        Break breakStmnt;
        if (lst.getChildAt(1) instanceof Break) {
            breakStmnt = (Break) lst.getChildAt(1);
        } else {
            breakStmnt = (Break) ((StatementBlock) lst.getChildAt(1)).getChildAt(0);
        }
        return new ProgramElement[] { Objects.requireNonNull(
            doBreak((NonTerminalProgramElement) pe, breakStmnt.getLabel(), breakStmnt),
            "a labelled break always transforms to a statement") };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
