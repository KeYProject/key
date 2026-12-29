/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.util.ArrayDeque;
import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.reference.IExecutionContext;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.rule.LoopApplyHeadRule;
import de.uka.ilkd.key.speclang.LoopContractImpl;

/**
 * This replaces all breaks and continues in a loop with {@code break l}, where {@code l} is a
 * specified label. It is used in the transformation of a for loop to a while loop.
 *
 * @see LoopApplyHeadRule
 * @see LoopContractImpl
 *
 * @author lanzinger
 */
public class InnerBreakAndContinueReplacer extends CreatingASTVisitor {

    /**
     * The break statement used to replace break statements.
     */
    private final Break breakOuter;

    /**
     * The break statement used to replace continue statements.
     */
    private final Break breakInner;

    private final ArrayDeque<Label> loopLabels = new ArrayDeque<>();
    private final ArrayDeque<MethodFrame> frames = new ArrayDeque<>();
    private int loopAndSwitchCascadeDepth;

    private StatementBlock result;

    /**
     *
     * @param block
     *        a block that begins with a loop.
     * @param loopLabels
     *        all labels belonging to the loop.
     * @param breakLabel
     *        the label used for break statements.
     * @param continueLabel
     *        the label used for continue statements.
     * @param services
     *        services.
     */
    public InnerBreakAndContinueReplacer(final StatementBlock block,
            final Iterable<Label> loopLabels, final Label breakLabel, final Label continueLabel,
            final Services services) {
        super(block, true, services);
        for (Label label : loopLabels) {
            this.loopLabels.push(label);
        }

        this.breakOuter = new Break(breakLabel);
        this.breakInner = new Break(continueLabel);
    }

    /**
     * Does the replacement and returns the result.
     *
     * @return the block with all labels in the loop replaced.
     * @see #start()
     */
    public StatementBlock replace() {
        start();
        return result;
    }

    /**
     * Does the replacement.
     *
     * @see #replace()
     */
    @Override
    public void start() {
        loopAndSwitchCascadeDepth = 0;
        stack.push(new ChangeFrame(root(), root().getPositionInfo()));
        walk(root());
        result = (StatementBlock) firstResult();
    }

    public StatementBlock getResult() {
        return result;
    }

    @Override
    protected void walk(final ProgramElement node) {
        if (node instanceof LoopStatement || node instanceof Switch) {
            loopAndSwitchCascadeDepth++;
        }
        if (node instanceof MethodFrame) {
            frames.push((MethodFrame) node);
        }
        super.walk(node);
        if (node instanceof MethodFrame) {
            frames.pop();
        }
        if (node instanceof LoopStatement || node instanceof Switch) {
            loopAndSwitchCascadeDepth--;
        }
    }

    @Override
    protected void performActionOnLoopInvariant(LoopStatement oldLoop, LoopStatement newLoop) {
        if (oldLoop != newLoop) {
            services.getSpecificationRepository().copyLoopInvariant(oldLoop, newLoop);
        }
    }

    @Override
    public void performActionOnContinue(final Continue x) {
        if (loopAndSwitchCascadeDepth == 0 && x.getProgramElementName() == null
                || x.getLabel() != null && loopLabels.contains(x.getLabel())) {
            addChild(breakInner);
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnBreak(final Break x) {
        if (loopAndSwitchCascadeDepth == 0 && x.getProgramElementName() == null
                || x.getLabel() != null && loopLabels.contains(x.getLabel())) {
            addChild(breakOuter);
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnMethodFrame(final MethodFrame x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            IProgramVariable resultVar =
                x.getProgramVariable() != null ? child(frame, idx++, IProgramVariable.class) : null;
            IExecutionContext execContext = child(frame, idx++, IExecutionContext.class);
            StatementBlock body = child(frame, idx, StatementBlock.class);
            addChild(new MethodFrame(resultVar, execContext, body, PositionInfo.UNDEFINED,
                List.of(x.getComments())));
            changed();
        } else {
            doDefaultAction(x);
        }
    }
}
