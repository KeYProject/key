/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.LinkedList;
import java.util.ListIterator;
import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.ExtList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Walks through a java AST in depth-left-fist-order. This walker is used to transform a loop (not
 * only while loops) according to the rules of the dynamic logic.
 */
@NullMarked
public class WhileInvariantTransformation extends WhileLoopTransformation {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(WhileInvariantTransformation.class);

    private JavaInfo javaInfo = null;

    private ProgramVariable cont = null;
    private ProgramVariable exc = null;
    private ProgramVariable rtrn = null;
    private ProgramVariable brk = null;
    private ProgramVariable thrownExc = null;
    private ProgramVariable excParam = null;
    private ProgramVariable returnExpr = null;

    private boolean continueOccurred = false;
    private boolean returnOccurred = false;

    private LinkedList<BreakToBeReplaced> breakList = null;

    /**
     * creates the WhileLoopTransformation for the transformation mode
     *
     * @param root the ProgramElement where to begin
     * @param outerLabel the ProgramElementName of the outer label
     * @param innerLabel the ProgramElementName of the inner label
     */
    public WhileInvariantTransformation(
            ProgramElement root, @Nullable ProgramElementName outerLabel,
            @Nullable ProgramElementName innerLabel, ProgramVariable cont, ProgramVariable exc,
            ProgramVariable excParam, ProgramVariable thrownException, ProgramVariable brk,
            ProgramVariable rtrn, @Nullable ProgramVariable returnExpr,
            LinkedList<BreakToBeReplaced> breakList, Services services) {

        super(root, outerLabel, innerLabel, services);
        this.cont = cont;
        this.exc = exc;
        this.excParam = excParam;
        this.thrownExc = thrownException;
        this.rtrn = rtrn;
        this.brk = brk;
        this.returnExpr = returnExpr;
        this.breakList = breakList;
        this.javaInfo = this.services.getJavaInfo();
    }

    /**
     * creates the WhileLoopTransformation for the check mode
     *
     * @param root the ProgramElement where to begin
     * @param inst the SVInstantiations if available
     */
    // check mode only collects breaks and flags; the transformation fields stay unset here
    @SuppressWarnings({ "NullAway", "initialization.fields.uninitialized" })
    public WhileInvariantTransformation(ProgramElement root, SVInstantiations inst,
            Services services) {
        super(root, inst, services);
        this.breakList = new LinkedList<>();
    }

    /**
     * returns true iff the loop to be transformed contains a continue referring to this loop
     */
    public boolean continueOccurred() {
        return continueOccurred;
    }

    /**
     * return true iff the loop to be transformed contains a return statement leading to abrupt
     * termination of the loop body
     */
    public boolean returnOccurred() {
        return returnOccurred;
    }

    /**
     * returns a list of breaks that lead to abrupt termination of the loop and have to be replaced
     */
    public LinkedList<BreakToBeReplaced> breakList() {
        return breakList;
    }

    public void performActionOnReturn(Return x) {
        boolean matched = true;
        if (!methodStack.isEmpty()) {
            methodStack.pop();
        } else {
            matched = false;
        }

        if (!matched) {
            if (runMode == CHECK) {
                needInnerLabel = true;
            } else {
                ExtList changeList =
                    Objects.requireNonNull(stack.peek(), "the transformation stack");
                if (!changeList.isEmpty() && changeList.getFirst() == CHANGED) {
                    changeList.removeFirst();
                }
                returnOccurred = true;
                Statement assignFlag = KeYJavaASTFactory.assign(rtrn, BooleanLiteral.TRUE);
                final StatementBlock stmnts;
                if (returnExpr != null) {
                    // Keep the PositionInfo because it is required for symbolic
                    // execution tree extraction and this assignment is the only
                    // unique representation of the replaced return
                    Statement assignExpr = KeYJavaASTFactory.assign(returnExpr,
                        Objects.requireNonNull(x.getExpression(), "no return expression in " + x),
                        x.getPositionInfo());

                    // changed order of statements to fix #991 (MT-1579)
                    stmnts = KeYJavaASTFactory.block(assignExpr, assignFlag, breakInnerLabel);
                } else
                // Keep the PositionInfo because it is required for symbolic
                // execution tree extraction and there is no other unique
                // representation of the replaced return
                {
                    stmnts = KeYJavaASTFactory.block(assignFlag,
                        KeYJavaASTFactory.breakStatement(Objects.requireNonNull(
                            breakInnerLabel.getLabel(), "no label in " + breakInnerLabel),
                            x.getPositionInfo()));
                }
                addChild(stmnts);
                changed();
            }
        } else {
            doDefaultAction(x);
        }
    }


    public void performActionOnContinue(Continue x) {
        if (replaceJumpStatement(x)
                || ((x.getLabel() != null) && (!labelStack.contains(x.getLabel())))) {
            continueOccurred = true;
            if (runMode == CHECK) {
                needInnerLabel = true;
            } else {
                Statement assign = KeYJavaASTFactory.assign(cont, BooleanLiteral.TRUE);
                // Keep the PositionInfo because it is required for symbolic
                // execution tree extraction and there is no other unique
                // representation of the replaced continue
                addChild(KeYJavaASTFactory.block(assign,
                    KeYJavaASTFactory.breakStatement(Objects.requireNonNull(
                        breakInnerLabel.getLabel(), "no label in " + breakInnerLabel),
                        x.getPositionInfo())));
                changed();
            }
        } else {
            doDefaultAction(x);
        }
    }

    public void performActionOnBreak(Break x) {
        boolean replaced = false;
        if (replaceJumpStatement(x)
                || ((x.getLabel() != null) && (!labelStack.contains(x.getLabel())))) {
            if (runMode == CHECK) {
                needInnerLabel = true;
                breakList.add(new BreakToBeReplaced(x));
            } else {
                ListIterator<BreakToBeReplaced> it = breakList.listIterator(0);
                while (it.hasNext()) {
                    BreakToBeReplaced b = it.next();
                    if (x == b.getBreak()) {
                        Statement assignFlag = KeYJavaASTFactory.assign(brk, BooleanLiteral.TRUE);
                        // Keep the PositionInfo because it is required for
                        // symbolic execution tree extraction and this
                        // assignment is the only unique representation of the
                        // replaced break
                        Statement assign = KeYJavaASTFactory.assign(
                            Objects.requireNonNull(b.getProgramVariable(),
                                "no flag variable for " + b),
                            BooleanLiteral.TRUE, x.getPositionInfo());
                        replaced = true;
                        addChild(KeYJavaASTFactory.block(assignFlag, assign, breakInnerLabel));
                        changed();
                        break;
                    }
                }
                if (!replaced) {
                    doDefaultAction(x);
                }
            }
        } else {
            doDefaultAction(x);
        }
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    public void performActionOnWhile(While x) {
        ExtList changeList = stack.peek();
        if (replaceBreakWithNoLabel == 0) {
            // the most outer while loop
            // get guard
            if (changeList.getFirst() == CHANGED) {
                changeList.removeFirst();
            }
            @SuppressWarnings("unused")
            Expression guard = ((Guard) changeList.removeFirst()).getExpression();
            Statement body = (Statement) (changeList.isEmpty() ? null : changeList.removeFirst());
            body = KeYJavaASTFactory.ifThen(
                Objects.requireNonNull(x.getGuardExpression(), "no guard expression in " + x),
                Objects.requireNonNull(body, "no loop body in " + x));
            if (breakInnerLabel != null) {
                // an unlabeled continue needs to be handled with (replaced)
                body = KeYJavaASTFactory.labeledStatement(Objects.requireNonNull(
                    breakInnerLabel.getLabel(), "no label in " + breakInnerLabel), body,
                    PositionInfo.UNDEFINED);
            }
            StatementBlock block = KeYJavaASTFactory.block(body);
            Statement newBody = block;
            if (breakOuterLabel != null) {
                // an unlabeled break occurs in the
                // while loop therefore we need a labeled statement
                newBody = KeYJavaASTFactory.labeledStatement(Objects.requireNonNull(
                    breakOuterLabel.getLabel(), "no label in " + breakOuterLabel), block,
                    PositionInfo.UNDEFINED);

            }

            Statement[] catchStatements = { KeYJavaASTFactory.assign(exc, BooleanLiteral.TRUE),
                KeYJavaASTFactory.assign(thrownExc, excParam) };

            Catch ctch = KeYJavaASTFactory.catchClause(KeYJavaASTFactory.parameterDeclaration(
                new TypeRef(Objects.requireNonNull(
                    javaInfo.getKeYJavaType("java.lang.Throwable"), "no Throwable type")),
                excParam), catchStatements);

            Branch[] branch = { ctch };
            Statement res = KeYJavaASTFactory.tryBlock(newBody, branch);
            addChild(res);
            changed();
        } else {
            if (!changeList.isEmpty() && changeList.getFirst() == CHANGED) {
                changeList.removeFirst();
                Expression guard = ((Guard) changeList.removeFirst()).getExpression();
                Statement body =
                    (Statement) (changeList.isEmpty() ? null : changeList.removeFirst());
                While newLoop = KeYJavaASTFactory.whileLoop(guard,
                    Objects.requireNonNull(body, "no loop body in " + x), x.getPositionInfo());
                services.getSpecificationRepository().copyLoopInvariant(x, newLoop);
                addChild(newLoop);
                changed();
            } else {
                doDefaultAction(x);
            }
        }
    }

    /**
     * Transform the body of an enhanced for loop for usage with invariant-theorems.
     *
     * The following restriction is made for enhanced for loops: There is only one label (no
     * inner/outer pair) needed, so innerlabel and outerlabel must be the same.
     *
     * The loop body is transformed like for a while loop (break/continue/return replaced, try+catch
     * added).
     *
     * If the top loop is an enhancedFor-loop transform it like a while loop.
     *
     * Due to the fact that the condition in enhanced loops has no side effects, things can be put
     * easier here.
     *
     * If the loop is not top most, act like the super class.
     */
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    public void performActionOnEnhancedFor(EnhancedFor x) {
        ExtList changeList = stack.peek();
        if (replaceBreakWithNoLabel == 0) {
            if (changeList.getFirst() == CHANGED) {
                changeList.removeFirst();
            }

            if (breakInnerLabel != breakOuterLabel) {
                LOGGER.warn("inner and outer label must be the same in "
                    + "WhileInvariantTransformation.performActionOnEnhancedFor");
            }

            Statement body = changeList.get(Statement.class);

            // label statement if there are returns / continue / breaks
            if (breakOuterLabel != null) {
                body = KeYJavaASTFactory.labeledStatement(Objects.requireNonNull(
                    breakOuterLabel.getLabel(), "no label in " + breakOuterLabel),
                    Objects.requireNonNull(body, "no loop body in " + x),
                    PositionInfo.UNDEFINED);
            }

            Statement[] catchStatements = { KeYJavaASTFactory.assign(exc, BooleanLiteral.TRUE),
                KeYJavaASTFactory.assign(thrownExc, excParam) };

            Catch ctch = KeYJavaASTFactory.catchClause(KeYJavaASTFactory.parameterDeclaration(
                new TypeRef(Objects.requireNonNull(
                    javaInfo.getKeYJavaType("java.lang.Throwable"), "no Throwable type")),
                excParam), catchStatements);

            addChild(KeYJavaASTFactory.tryBlock(
                Objects.requireNonNull(body, "no loop body"), ctch));
            changed();
        } else {
            super.performActionOnEnhancedFor(x);
        }
    }

}
