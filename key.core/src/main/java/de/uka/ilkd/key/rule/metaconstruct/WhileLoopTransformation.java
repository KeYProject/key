/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ExpressionStatement;
import de.uka.ilkd.key.java.ast.reference.IExecutionContext;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.java.visitor.ChangeFrame;
import de.uka.ilkd.key.java.visitor.CreatingASTVisitor;
import de.uka.ilkd.key.java.visitor.ProgVarReplaceVisitor;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.LoopContract;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Walks through a java AST in depth-left-fist-order. This walker is used to transform a loop (not
 * only while loops) according to the rules of the dynamic logic.
 */
public class WhileLoopTransformation extends CreatingASTVisitor {
    private static final Logger LOGGER = LoggerFactory.getLogger(WhileLoopTransformation.class);

    protected static final int TRANSFORMATION = 0;
    protected static final int CHECK = 1;

    /** the replacement element */
    protected ProgramElement replacement;
    /** break outerlabel */
    protected Break breakOuterLabel;
    /** break innerlabel */
    protected Break breakInnerLabel;
    /**  */
    protected final List<Label> labelList = new ArrayList<>();
    /**
     * if there is a loop inside the loop the breaks of these inner loops have not to be replaced.
     * The replaceBreakWithNoLabel counts the depth of the loop cascades. Replacements are only
     * performed if the value of the variable is zero.
     */
    protected int replaceBreakWithNoLabel;
    /**
     * there are two modes the visitor can be run. The check and transformation mode. In the check
     * mode it is only looked if there are unlabeled break and continues that needs to be replaced,
     * the transformation mode performs the unwinding of the loop with all necessary replacements
     */
    protected final int runMode;
    /**
     * indicates if an unlabled break has been found and an outer label is needed
     */
    protected boolean needOuterLabel = false;
    /**
     * Indicates if an unlabled continue has been found or if a labelled continue with a label
     * outside of the loop currently transformed has been found. Then an inner label is needed.
     */
    protected boolean needInnerLabel = false;
    /**
     * counts the number of labelled continues with an label outside the while loop that is
     * transformed
     */
    protected int newLabels = 0;

    /**
     * if run in check mode there are normally schemavaribles, so we need the instantiations of them
     */
    protected SVInstantiations instantiations = SVInstantiations.EMPTY_SVINSTANTIATIONS;

    /**
     * the result of the transformation
     */
    protected ProgramElement result = null;

    protected final ArrayDeque<Label> labelStack = new ArrayDeque<>();

    protected final ArrayDeque<MethodFrame> methodStack = new ArrayDeque<>();

    /**
     * creates the WhileLoopTransformation for the transformation mode
     *
     * @param root the ProgramElement where to begin
     * @param outerLabel the ProgramElementName of the outer label
     * @param innerLabel the ProgramElementName of the inner label
     * @param services services instance
     */
    public WhileLoopTransformation(ProgramElement root, ProgramElementName outerLabel,
            ProgramElementName innerLabel, Services services) {
        super(root, true, services);
        breakOuterLabel =
            (outerLabel == null ? null : KeYJavaASTFactory.breakStatement(outerLabel));
        breakInnerLabel =
            (innerLabel == null ? null : KeYJavaASTFactory.breakStatement(innerLabel));
        replaceBreakWithNoLabel = 0;
        runMode = TRANSFORMATION;
    }

    /**
     * creates the WhileLoopTransformation for the check mode
     *
     * @param root the ProgramElement where to begin
     * @param inst the SVInstantiations if available
     * @param services services instance
     */
    public WhileLoopTransformation(ProgramElement root, SVInstantiations inst, Services services) {
        super(root, true, services);
        instantiations = (inst == null ? SVInstantiations.EMPTY_SVINSTANTIATIONS : inst);
        replaceBreakWithNoLabel = 0;
        runMode = CHECK;
    }

    private static Statement[] getInnerBlockStatements(IForUpdates updates, Statement body,
            For remainder, final int updateSize) {
        Statement[] innerBlockStatements = new Statement[updateSize + 2];
        innerBlockStatements[0] = body;
        if (updates != null) {
            for (int copyStatements = 0; copyStatements < updateSize; copyStatements++) {
                innerBlockStatements[copyStatements + 1] =
                    (ExpressionStatement) updates.getExpressionAt(copyStatements);
            }
        }
        innerBlockStatements[updateSize + 1] = remainder;
        return innerBlockStatements;
    }

    /**
     * returns true if an inner label is needed
     *
     * @return boolean as described above
     */
    public boolean innerLabelNeeded() {
        return needInnerLabel;
    }

    /**
     * returns true if an outer label is needed
     *
     * @return boolean as described above
     */
    public boolean outerLabelNeeded() {
        return needOuterLabel;
    }

    /**
     * the action that is performed just before leaving the node the last time
     *
     * @param node respective node as program element
     */
    @Override
    protected void doAction(ProgramElement node) {
        if (runMode == CHECK) {
            // in check mode we look only for unlabeled breaks and continues
            if (node instanceof Break || node instanceof Continue || node instanceof SchemaVariable
                    || node instanceof Return) {
                node.visit(this);
            }
        } else {
            node.visit(this);
        }
    }

    /** starts the walker */
    @Override
    public void start() {
        replaceBreakWithNoLabel = -1;
        stack.push(new ChangeFrame(root(), root().getPositionInfo()));
        walk(root());
        if (runMode == TRANSFORMATION) {
            result = firstResult();
        }
    }

    public ProgramElement result() {
        return result;
    }

    /**
     * walks through the AST. While keeping track of the current node
     *
     * @param node the JavaProgramElement the walker is at
     */
    @Override
    protected void walk(ProgramElement node) {
        if ((node instanceof LoopStatement) || (node instanceof Switch)) {
            replaceBreakWithNoLabel++;
        }
        if (node instanceof LabeledStatement labeled) {
            labelStack.push(labeled.getLabel());
        }
        if (node instanceof MethodFrame) {
            methodStack.push((MethodFrame) node);
        }

        super.walk(node);
        if (runMode == CHECK) {
            if (needOuterLabel && needInnerLabel) {
                // both labels are needed so if we just look for the necessary
                // schemavariables we can stop here
                return;
            }
        }
        if (node instanceof LoopStatement || node instanceof Switch) {
            replaceBreakWithNoLabel--;
        }
    }

    @Override
    public String toString() {
        return String.valueOf(stack.peek().children());
    }

    /**
     * the implemented default action is called if a program element is, and if it has children all
     * its children too are left unchanged
     *
     * @param x source element
     */
    @Override
    protected void doDefaultAction(SourceElement x) {
        super.doDefaultAction(x);
    }

    @Override
    public void performActionOnSchemaVariable(SchemaVariable sv) {
        Object buffer = instantiations.getInstantiation(sv);
        if (buffer == null) {
            // we cannont decide whether there are unlabeled breaks that is why
            // both labeled are needed
            needInnerLabel = true;
            needOuterLabel = true;
        } else {
            if (buffer instanceof ProgramElement pe) {
                walk(pe);
            } else {
                final ImmutableList<?> aope = (ImmutableList<?>) buffer;
                for (int iterate = 0; iterate < aope.size(); iterate++) {
                    ProgramElement pe = (Statement) aope.get(iterate);
                    if (pe != null) {
                        walk(pe);
                    }
                }
            }
        }
    }

    @Override
    public void performActionOnBlockContract(StatementBlock oldBlock, StatementBlock newBlock) {
        if (oldBlock == newBlock) {
            return;
        }
        ImmutableSet<BlockContract> bcs =
            services.getSpecificationRepository().getBlockContracts(oldBlock);
        if (bcs != null) {
            for (BlockContract bc : bcs) {
                services.getSpecificationRepository().addBlockContract(bc.setBlock(newBlock));
            }
        }
    }

    @Override
    public void performActionOnLoopContract(StatementBlock oldBlock, StatementBlock newBlock) {
        if (oldBlock == newBlock) {
            return;
        }
        ImmutableSet<LoopContract> lcs =
            services.getSpecificationRepository().getLoopContracts(oldBlock);
        if (lcs != null) {
            for (LoopContract lc : lcs) {
                services.getSpecificationRepository().addLoopContract(lc.setBlock(newBlock));
            }
        }
    }

    @Override
    protected void performActionOnLoopInvariant(LoopStatement oldLoop, LoopStatement newLoop) {
        if (oldLoop != newLoop) {
            services.getSpecificationRepository().copyLoopInvariant(oldLoop, newLoop);
        }
    }

    @Override
    public void performActionOnLoopContract(LoopStatement oldLoop, LoopStatement newLoop) {
        if (oldLoop == newLoop) {
            return;
        }
        ImmutableSet<LoopContract> lcs =
            services.getSpecificationRepository().getLoopContracts(oldLoop);
        if (lcs != null) {
            for (LoopContract lc : lcs) {
                services.getSpecificationRepository().addLoopContract(lc.setLoop(newLoop));
            }
        }
    }

    protected boolean replaceJumpStatement(LabelJumpStatement x) {
        if (replaceBreakWithNoLabel == 0 && x.getProgramElementName() == null) {
            return true;
        }
        return labelList.contains(x.getProgramElementName());
    }

    @Override
    public void performActionOnBreak(Break x) {
        if (replaceJumpStatement(x)) {
            if (runMode == CHECK) {
                needOuterLabel = true;
            } else {
                needOuterLabel = true;
                addChild(breakOuterLabel);
                changed();
            }
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnContinue(Continue x) {
        if (replaceJumpStatement(x)) {
            if (runMode == CHECK) {
                needInnerLabel = true;
            } else {
                needInnerLabel = true;
                addChild(breakInnerLabel);
                changed();
            }
        } else if ((x.getLabel() != null) && (!labelStack.contains(x.getLabel()))) {
            if (runMode == CHECK) {
                needInnerLabel = true;
            } else if (runMode == TRANSFORMATION) {
                needInnerLabel = true;
                // Keep the PositionInfo because it is required for symbolic
                // execution tree extraction and this assignment is the only
                // unique representation of the replaced continue
                addChild(KeYJavaASTFactory.breakStatement(breakInnerLabel.getLabel(),
                    x.getPositionInfo()));
                changed();
            }
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnFor(For x) {
        ChangeFrame frame = stack.peek();
        if (replaceBreakWithNoLabel == 0) {
            // most outer for loop
            int idx = 0;
            ILoopInit inits =
                x.getILoopInit() != null ? child(frame, idx++, ILoopInit.class) : null;
            Guard guard;
            if (x.getGuard() != null) {
                guard = child(frame, idx++, Guard.class);
                if (guard.getExpression() == null) {
                    guard = KeYJavaASTFactory.trueGuard();
                }
            } else {
                guard = KeYJavaASTFactory.trueGuard();
            }
            IForUpdates updates =
                x.getIForUpdates() != null ? child(frame, idx++, IForUpdates.class) : null;
            Statement body = x.getBody() != null ? child(frame, idx, Statement.class) : null;
            IForUpdates unchangedUpdates = x.getIForUpdates();
            For remainder = KeYJavaASTFactory.forLoop(x.getGuard(), unchangedUpdates, x.getBody());
            if (innerLabelNeeded() && breakInnerLabel != null) {
                body = KeYJavaASTFactory.labeledStatement(breakInnerLabel.getLabel(), body,
                    PositionInfo.UNDEFINED);
            }
            final int updateSize = updates == null ? 0 : updates.size();
            Statement[] innerBlockStatements =
                getInnerBlockStatements(updates, body, remainder, updateSize);
            final int initSize = inits == null ? 0 : inits.size();
            final Statement[] outerBlockStatements = new Statement[initSize + 1];
            if (inits != null) {
                for (int copyStatements = 0; copyStatements < initSize; copyStatements++) {
                    outerBlockStatements[copyStatements] = inits.getInits().get(copyStatements);
                }
            }
            outerBlockStatements[initSize] =
                KeYJavaASTFactory.ifThen(guard.getExpression(), innerBlockStatements);
            if (outerLabelNeeded() && breakOuterLabel != null) {
                addChild(KeYJavaASTFactory.labeledStatement(breakOuterLabel.getLabel(),
                    outerBlockStatements, PositionInfo.UNDEFINED));
            } else {
                addChild(KeYJavaASTFactory.block(outerBlockStatements));
            }
            changed();
        } else {
            super.performActionOnFor(x);
        }
    }

    /**
     * perform the loop transformation on an enhanced for loop (Java5)
     *
     * If the enhanced for loop is the toplevel loop nothing happens - return the loop itself, as
     * enhanced for loops cannot be unwound, a log message is issued.
     *
     * If it is a loop deeper in the AST a new object is created if needed or the original loop
     * returned.
     *
     * @param x EnhancedFor loop statement
     * @author mulbrich
     */
    @Override
    public void performActionOnEnhancedFor(EnhancedFor x) {
        if (replaceBreakWithNoLabel == 0) {
            // the outermost loop
            LOGGER.error("Enhanced for loops may not be toplevel in WhileLoopTransformation");
            doDefaultAction(x);
        } else {
            super.performActionOnEnhancedFor(x);
        }
    }

    /**
     * Performs the unwinding of the loop Warning: The unwinding does not comply with the rule in
     * the KeY book up to 100% The difference is revealed by the following example:
     * <code> Label1:while(c){b}</code> According to the KeY book the transformation should be
     * <code> if(c) l':{l'':{p#} Label1:while(c){b}}</code> This implementation creates however.
     * <code> Label1:if(c) l':{l'':{p#} while(c){b}}</code> Check if this is ok when labeled
     * continue statements are involved.
     *
     * @param x the while statement
     */
    @Override
    public void performActionOnWhile(While x) {
        if (replaceBreakWithNoLabel == 0) {
            ChangeFrame frame = stack.peek();
            int idx = 0;
            Expression guard = x.getGuard() != null
                    ? child(frame, idx++, Guard.class).getExpression()
                    : null;
            Statement body =
                x.getBody() != null ? child(frame, idx, Statement.class) : null;

            // rename all occ. variables in the body (same name but different object)
            ProgVarReplaceVisitor replacer = new ProgVarReplaceVisitor(body,
                new LinkedHashMap<>(), true, services);
            replacer.start();
            body = (Statement) replacer.result();

            if (innerLabelNeeded() && breakInnerLabel != null) {
                // an unlabeled continue needs to be handled with (replaced)
                body = KeYJavaASTFactory.labeledStatement(breakInnerLabel.getLabel(), body,
                    PositionInfo.UNDEFINED);
            }
            Then then = null;
            StatementBlock block = KeYJavaASTFactory.block(body, (Statement) root());
            if (outerLabelNeeded() && breakOuterLabel != null) {
                // an unlabeled break occurs in the
                // while loop therefore we need a labeled statement
                then = KeYJavaASTFactory.thenBlock(KeYJavaASTFactory.labeledStatement(
                    breakOuterLabel.getLabel(), block, PositionInfo.UNDEFINED));

            } else {
                then = KeYJavaASTFactory.thenBlock(block);
            }
            addChild(KeYJavaASTFactory.ifThen(guard, then));
            changed();
        } else {
            super.performActionOnWhile(x);
        }
    }

    @Override
    public void performActionOnDo(Do x) {
        ChangeFrame frame = stack.peek();
        if (replaceBreakWithNoLabel == 0) {
            // the most outer do loop
            int idx = 0;
            Statement body = x.getBody() != null ? child(frame, idx++, Statement.class) : null;
            Expression guard = x.getGuard() != null
                    ? child(frame, idx, Guard.class).getExpression()
                    : null;
            Statement unwindedBody = null;
            if (innerLabelNeeded() && breakInnerLabel != null) {
                // an unlabeled continue needs to be handled with (replaced)
                unwindedBody = KeYJavaASTFactory.labeledStatement(breakInnerLabel.getLabel(), body,
                    PositionInfo.UNDEFINED);
            } else {
                unwindedBody = body;
            }
            Statement resultStatement = null;
            While newLoop = KeYJavaASTFactory.whileLoop(guard, x.getBody(), x.getPositionInfo());
            services.getSpecificationRepository().copyLoopInvariant(x, newLoop);
            StatementBlock block = KeYJavaASTFactory.block(unwindedBody, newLoop);

            if (outerLabelNeeded() && breakOuterLabel != null) {
                // an unlabeled break occurs in the
                // body therefore we need a labeled statement
                resultStatement = KeYJavaASTFactory.labeledStatement(breakOuterLabel.getLabel(),
                    block, PositionInfo.UNDEFINED);
            } else {
                resultStatement = block;
            }
            addChild(resultStatement);
            changed();
        } else {
            super.performActionOnDo(x);
        }
    }

    @Override
    public void performActionOnMethodFrame(MethodFrame x) {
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
