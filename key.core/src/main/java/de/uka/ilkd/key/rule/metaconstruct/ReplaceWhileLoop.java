/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.statement.EnhancedFor;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.MethodFrame;
import de.uka.ilkd.key.java.ast.statement.While;
import de.uka.ilkd.key.java.visitor.CreatingASTVisitor;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.ExtList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This visitor is used to identify and replace the while loop in invariant rule.
 *
 * It can be applied to EnhancedFors also.
 *
 * @see WhileInvariantTransformer
 * @see WhileInvariantTransformation
 */
@NullMarked
public class ReplaceWhileLoop extends CreatingASTVisitor {

    private boolean firstWhileFound = false;
    private boolean replaced = false;
    private @Nullable StatementBlock toInsert = null;
    private @Nullable LoopStatement theLoop = null;
    private int lastMethodFrameBeforeLoop = -1;

    private @Nullable KeYJavaType returnType = null;

    private int currentMethodFrame = -1;
    private int firstLoopPos = -1;
    /**
     * if run in check mode there are normally schemavaribles, so we need the instantiations of them
     */
    protected SVInstantiations instantiations = SVInstantiations.EMPTY_SVINSTANTIATIONS;

    /**
     * the result of the transformation
     */
    protected @Nullable ProgramElement result = null;

    /**
     * creates the WhileLoopTransformation for the transformation mode
     *
     * @param root the ProgramElement where to begin
     *
     */
    public ReplaceWhileLoop(ProgramElement root, @Nullable StatementBlock toInsert,
            Services services) {
        super(root, true, services);
        this.toInsert = toInsert;
        firstWhileFound = false;
    }

    /**
     * creates the WhileLoopTransformation for the check mode
     *
     * @param root the ProgramElement where to begin
     * @param inst the SVInstantiations if available
     */
    public ReplaceWhileLoop(ProgramElement root, SVInstantiations inst,
            @Nullable StatementBlock toInsert, Services services) {
        super(root, true, services);
        this.toInsert = toInsert;
        firstWhileFound = false;
        instantiations = (inst == null ? SVInstantiations.EMPTY_SVINSTANTIATIONS : inst);
    }

    protected void walk(ProgramElement node) {
        if ((node instanceof While || node instanceof EnhancedFor) && !firstWhileFound) {
            firstWhileFound = true;
            firstLoopPos = depth();
            theLoop = (LoopStatement) node;
            lastMethodFrameBeforeLoop = currentMethodFrame;
        }
        if (node instanceof MethodFrame) {
            currentMethodFrame = depth();
        }


        super.walk(node);
    }


    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    public void start() {
        stack.push(new ExtList());
        walk(root());
        ExtList el = stack.peek();
        int i = 0;
        while (!(el.get(i) instanceof ProgramElement)) {
            i++;
        }
        result = (ProgramElement) stack.peek().get(i);
    }

    public @Nullable ProgramElement result() {
        return result;
    }


    public @Nullable KeYJavaType returnType() {
        return returnType;
    }

    public @Nullable Statement getTheLoop() {
        return theLoop;
    }

    public void performActionOnMethodFrame(MethodFrame x) {
        if (lastMethodFrameBeforeLoop == depth()) {
            IProgramVariable res = x.getProgramVariable();
            if (res != null) {
                returnType = res.getKeYJavaType();
            }
        }

        super.performActionOnMethodFrame(x);
    }

    public void performActionOnWhile(While x) {
        if (firstLoopPos == depth() && !replaced) {
            replaced = true;
            if (toInsert == null) {
                stack.pop();
            } else {
                addChild(toInsert);
            }
            changed();
        } else {
            super.performActionOnWhile(x);
        }
    }

    /*
     * spot the first the loop and remember it. This loop may be a while or also a foreach loop
     */
    public void performActionOnEnhancedFor(EnhancedFor x) {
        if (firstLoopPos == depth() && !replaced) {
            replaced = true;
            if (toInsert == null) {
                stack.pop();
            } else {
                addChild(toInsert);
            }
            changed();
        } else {
            super.performActionOnEnhancedFor(x);
        }
    }
}
