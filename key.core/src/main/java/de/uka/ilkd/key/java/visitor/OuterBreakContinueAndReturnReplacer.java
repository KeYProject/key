/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.reference.IExecutionContext;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;

public class OuterBreakContinueAndReturnReplacer extends CreatingASTVisitor {

    private final Break breakOut;
    private final Map<Label, LocationVariable> breakFlags;
    private final Map<Label, LocationVariable> continueFlags;
    private final LocationVariable returnFlag;
    private final LocationVariable returnValue;
    private final LocationVariable exception;

    private final ArrayDeque<Label> labels = new ArrayDeque<>();
    private final ArrayDeque<MethodFrame> frames = new ArrayDeque<>();
    private int loopAndSwitchCascadeDepth;

    private StatementBlock result;

    public OuterBreakContinueAndReturnReplacer(final StatementBlock block,
            final Iterable<Label> alwaysInnerLabels, final Label breakOutLabel,
            final Map<Label, LocationVariable> breakFlags,
            final Map<Label, LocationVariable> continueFlags, final LocationVariable returnFlag,
            final LocationVariable returnValue, final LocationVariable exception,
            final Services services) {
        super(block, true, services);
        for (Label label : alwaysInnerLabels) {
            this.labels.push(label);
        }
        this.breakOut = new Break(breakOutLabel);
        this.breakFlags = breakFlags;
        this.continueFlags = continueFlags;
        this.returnFlag = returnFlag;
        this.returnValue = returnValue;
        this.exception = exception;
    }

    public StatementBlock replace() {
        start();
        return result;
    }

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
        if (node instanceof LabeledStatement labeled) {
            labels.push(labeled.getLabel());
        }
        if (node instanceof MethodFrame) {
            frames.push((MethodFrame) node);
        }
        super.walk(node);
        if (node instanceof MethodFrame) {
            frames.pop();
        }
        if (node instanceof LabeledStatement) {
            labels.pop();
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
    public void performActionOnBreak(final Break x) {
        performActionOnJump(x, breakFlags);
    }

    @Override
    public void performActionOnContinue(final Continue x) {
        performActionOnJump(x, continueFlags);
    }

    private void performActionOnJump(final LabelJumpStatement x,
            final Map<Label, LocationVariable> flags) {
        if (isJumpToOuterLabel(x)) {
            final LocationVariable flag = flags.get(x.getLabel());
            assert flag != null : "a label flag must not be null";
            final Statement assign =
                KeYJavaASTFactory.assign(flag, BooleanLiteral.TRUE, x.getPositionInfo());
            final Statement[] statements = { assign, breakOut };
            addChild(new StatementBlock(statements));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    private boolean isJumpToOuterLabel(final LabelJumpStatement x) {
        return loopAndSwitchCascadeDepth == 0 && x.getProgramElementName() == null
                || x.getLabel() != null && !labels.contains(x.getLabel());
    }

    @Override
    public void performActionOnReturn(final Return x) {
        if (frames.isEmpty()) {
            Statement assignFlag =
                KeYJavaASTFactory.assign(returnFlag, BooleanLiteral.TRUE, x.getPositionInfo());
            final Statement[] statements;
            if (returnValue == null) {
                statements = new Statement[] { assignFlag, breakOut };
            } else {
                Statement assignValue =
                    KeYJavaASTFactory.assign(returnValue, x.getExpression(), x.getPositionInfo());
                statements = new Statement[] { assignFlag, assignValue, breakOut };
            }
            addChild(new StatementBlock(statements));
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

    @Override
    public void performActionOnFinally(Finally x) {
        ChangeFrame frame = stack.peek();
        final List<Statement> statements;
        if (frame.isChanged()) {
            statements = statements(frame, 0);
        } else {
            statements = new ArrayList<>();
            if (x.getBody() != null) {
                statements.add(x.getBody());
            }
        }

        Map<ProgramVariable, ProgramVariable> oldFlags = new LinkedHashMap<>();
        for (ProgramVariable flag : breakFlags.values()) {
            addOldFlag(oldFlags, flag);
        }
        for (ProgramVariable flag : continueFlags.values()) {
            addOldFlag(oldFlags, flag);
        }
        addOldFlag(oldFlags, returnFlag);
        addOldFlag(oldFlags, exception);

        List<Statement> newStatements = new ArrayList<>();
        // Remember current flags.
        for (Entry<ProgramVariable, ProgramVariable> entry : oldFlags.entrySet()) {
            newStatements.add(KeYJavaASTFactory.declare(entry.getValue(), entry.getKey(),
                entry.getValue().getTypeReference()));
        }
        // Reset flags.
        for (ProgramVariable flag : oldFlags.keySet()) {
            newStatements.add(
                KeYJavaASTFactory.assign(flag, flag.getKeYJavaType().getDefaultValue()));
        }
        // Execute finally-block.
        newStatements.addAll(statements);
        // Restore flags.
        for (Entry<ProgramVariable, ProgramVariable> entry : oldFlags.entrySet()) {
            newStatements.add(KeYJavaASTFactory.assign(entry.getKey(), entry.getValue()));
        }

        addChild(new Finally(new StatementBlock(newStatements.toArray(new Statement[0]))));
        changed();
    }

    private void addOldFlag(Map<ProgramVariable, ProgramVariable> oldFlags, ProgramVariable flag) {
        if (flag == null) {
            return;
        }
        oldFlags.put(flag,
            new LocationVariable(
                new ProgramElementName(
                    flag.getProgramElementName().toString() + "__BEFORE_FINALLY"),
                flag.getTypeReference()));
    }
}
