/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.ccatch.CcatchNonstandardParameterDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ClassInitializer;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.declaration.Modifier;
import de.uka.ilkd.key.java.ast.declaration.ParameterDeclaration;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.expression.*;
import de.uka.ilkd.key.java.ast.expression.operator.*;
import de.uka.ilkd.key.java.ast.reference.*;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * Walks through a java AST in depth-left-fist-order.
 */
public abstract class CreatingASTVisitor extends JavaASTVisitor {

    /**  */
    protected final Deque<ChangeFrame> stack = new ArrayDeque<>();

    boolean preservesPositionInfo = true;

    /**
     * create the CreatingASTVisitor
     *
     * @param root
     *        the ProgramElement where to begin
     * @param preservesPos
     *        whether the position should be preserved
     * @param services
     *        the services instance
     */
    protected CreatingASTVisitor(ProgramElement root, boolean preservesPos, Services services) {
        super(root, services);
        this.preservesPositionInfo = preservesPos;
    }

    public boolean preservesPositionInfo() {
        return preservesPositionInfo;
    }

    @Override
    protected void walk(ProgramElement node) {
        stack.push(new ChangeFrame(node, node.getPositionInfo()));
        super.walk(node);
    }

    @Override
    public String toString() {
        return String.valueOf(stack.peek().children());
    }

    /**
     * called if the program element x is unchanged
     *
     * @param x
     *        The {@link SourceElement}.
     */
    @Override
    protected void doDefaultAction(SourceElement x) {
        if (x == null) {
            addChild((ProgramElement) null);
        } else if (x instanceof ProgramElement pe) {
            addChild(pe);
        } else {
            throw new IllegalStateException("Cannot add non-program source element " + x);
        }
    }

    protected PositionInfo positionOf(ProgramElement x) {
        return preservesPositionInfo ? x.getPositionInfo() : PositionInfo.UNDEFINED;
    }

    protected List<Comment> commentsOf(ProgramElement x) {
        return x.getComments().toList();
    }

    protected List<TextualJMLConstruct> attachedJmlOf(ProgramElement x) {
        List<TextualJMLConstruct> result = new ArrayList<>();
        for (TextualJMLConstruct construct : x.getAttachedJml()) {
            result.add(construct);
        }
        return result;
    }

    protected <T extends ProgramElement> T child(ChangeFrame frame, int index, Class<T> type) {
        return frame.child(index, type);
    }

    protected <T extends ProgramElement> @Nullable T optionalChild(ChangeFrame frame, int index,
            Class<T> type) {
        return frame.optionalChild(index, type);
    }

    protected <T extends ProgramElement> List<T> elements(ChangeFrame frame, int fromIndex,
            Class<T> type) {
        List<T> result = new ArrayList<>();
        int count = frame.childCount();
        for (int i = fromIndex; i < count; i++) {
            result.add(child(frame, i, type));
        }
        return result;
    }

    protected List<Statement> statements(ChangeFrame frame, int fromIndex) {
        return elements(frame, fromIndex, Statement.class);
    }

    protected List<Expression> expressions(ChangeFrame frame, int fromIndex) {
        return elements(frame, fromIndex, Expression.class);
    }

    protected List<Expression> expressions(ChangeFrame frame, int fromIndex, int toIndex) {
        List<Expression> result = new ArrayList<>();
        for (int i = fromIndex; i < toIndex; i++) {
            result.add(child(frame, i, Expression.class));
        }
        return result;
    }

    protected @Nullable ProgramElement firstResult() {
        for (ProgramElement child : stack.peek().children()) {
            if (child != null) {
                return child;
            }
        }
        return null;
    }

    @Override
    public void performActionOnAssert(Assert x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression condition = child(frame, 0, Expression.class);
            Expression message = optionalChild(frame, 1, Expression.class);
            addChild(new Assert(x, condition, message, positionOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnEmptyStatement(EmptyStatement x) {
        doDefaultAction(x);
    }

    @Override
    public void performActionOnStatementBlock(final StatementBlock x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            StatementBlock newBlock = new StatementBlock(positionOf(x), commentsOf(x),
                ImmutableList.fromList(statements(frame, 0)), attachedJmlOf(x));
            performActionOnBlockContract(x, newBlock);
            performActionOnLoopContract(x, newBlock);
            addChild(newBlock);
            changed();
        } else {
            doDefaultAction(x);
            performActionOnBlockContract(x, x);
            performActionOnLoopContract(x, x);
        }
    }

    @Override
    public void performActionOnMergePointStatement(MergePointStatement x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            IProgramVariable identifier = child(frame, 0, IProgramVariable.class);
            MergePointStatement newMps = new MergePointStatement(positionOf(x), commentsOf(x),
                x.getContext(), identifier);
            performActionOnMergeContract(x, newMps);
            addChild(newMps);
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    protected void performActionOnMergeContract(MergePointStatement oldLoop,
            MergePointStatement newLoop) {
        // do nothing
    }

    protected void performActionOnLoopInvariant(LoopStatement oldLoop, LoopStatement newLoop) {
        // do nothing
    }

    // eee
    @Override
    public void performActionOnWhile(While x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            Guard guard = x.getGuard() != null ? child(frame, idx++, Guard.class) : null;
            Statement body = x.getBody() != null ? child(frame, idx, Statement.class) : null;

            While newX = preservesPositionInfo ? new While(x, guard, body)
                    : new While(PositionInfo.UNDEFINED, commentsOf(x), guard, body,
                        attachedJmlOf(x));
            performActionOnLoopInvariant(x, newX);
            performActionOnLoopContract(x, newX);
            addChild(newX);
            changed();
        } else {
            doDefaultAction(x);
            performActionOnLoopInvariant(x, x);
            performActionOnLoopContract(x, x);
        }
    }

    // Bugfix in 2021: This has been made similar to the while case.
    // (without fully understanding the former)
    @Override
    public void performActionOnFor(final For x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ILoopInit inits =
                x.getILoopInit() != null ? child(frame, idx++, ILoopInit.class) : null;
            IGuard guard = x.getGuard() != null ? child(frame, idx++, IGuard.class) : null;
            IForUpdates updates =
                x.getIForUpdates() != null ? child(frame, idx++, IForUpdates.class) : null;
            Statement body = x.getBody() != null ? child(frame, idx, Statement.class) : null;

            For newX = preservesPositionInfo ? new For(x, inits, updates, guard, body)
                    : new For(PositionInfo.UNDEFINED, commentsOf(x), inits, updates, guard, body,
                        attachedJmlOf(x));
            performActionOnLoopInvariant(x, newX);
            performActionOnLoopContract(x, newX);
            addChild(newX);
            changed();
        } else {
            doDefaultAction(x);
            performActionOnLoopInvariant(x, x);
            performActionOnLoopContract(x, x);
        }
    }

    // eee
    @Override
    public void performActionOnDo(Do x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            Statement body = x.getBody() != null ? child(frame, idx++, Statement.class) : null;
            Guard guard = x.getGuard() != null ? child(frame, idx, Guard.class) : null;

            Do newX = preservesPositionInfo ? new Do(x, guard, body)
                    : new Do(PositionInfo.UNDEFINED, commentsOf(x), guard, body, attachedJmlOf(x));
            performActionOnLoopInvariant(x, newX);
            addChild(newX);
            changed();
        } else {
            doDefaultAction(x);
            performActionOnLoopInvariant(x, x);
        }
    }

    @Override
    public void performActionOnIf(If x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression condition = child(frame, 0, Expression.class);
            Then thenBranch = child(frame, 1, Then.class);
            Else elseBranch = optionalChild(frame, 2, Else.class);
            addChild(preservesPositionInfo ? new If(x, condition, thenBranch, elseBranch)
                    : new If(PositionInfo.UNDEFINED, commentsOf(x), condition, thenBranch,
                        elseBranch));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnThen(Then x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Statement body = child(frame, 0, Statement.class);
            addChild(preservesPositionInfo ? new Then(x, body)
                    : new Then(PositionInfo.UNDEFINED, commentsOf(x), body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // eee
    @Override
    public void performActionOnVariableSpecification(VariableSpecification x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            IProgramVariable pv = child(frame, 0, IProgramVariable.class);
            Expression initializer = optionalChild(frame, 1, Expression.class);
            addChild(new VariableSpecification(positionOf(x), commentsOf(x), initializer, pv,
                x.getDimensions(), pv.getKeYJavaType()));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // eee
    @Override
    public void performActionOnFieldReference(FieldReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            ProgramElement variableChild = child(frame, idx, ProgramElement.class);
            ProgramVariable pv;
            if (variableChild instanceof ProgramVariable programVariable) {
                pv = programVariable;
            } else if (variableChild instanceof FieldReference fieldReference) {
                pv = fieldReference.getProgramVariable();
            } else {
                throw new IllegalStateException(
                    "Unexpected field reference variable child " + variableChild.getClass());
            }
            addChild(new FieldReference(positionOf(x), commentsOf(x), pv, prefix));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnSchematicFieldReference(SchematicFieldReference sfr) {
        performActionOnFieldReference(sfr);
    }

    // eee
    @Override
    public void performActionOnMethodReference(MethodReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix rp =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            MethodName name = child(frame, idx++, MethodName.class);
            List<Expression> args = expressions(frame, idx);
            addChild(new MethodReference(positionOf(x), commentsOf(x), rp, name,
                ImmutableList.fromList(args)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnTypeReference(final TypeReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            ProgramElementName name = child(frame, idx, ProgramElementName.class);
            addChild(new TypeRef(positionOf(x), commentsOf(x), name, x.getAnnotations(),
                x.getDimensions(), prefix, x.getKeYJavaType()));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnElse(Else x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Statement body = child(frame, 0, Statement.class);
            addChild(preservesPositionInfo ? new Else(x, body)
                    : new Else(PositionInfo.UNDEFINED, commentsOf(x), body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // eee
    @Override
    public void performActionOnCase(Case x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            Expression expression =
                x.getExpression() != null ? child(frame, idx++, Expression.class) : null;
            List<Statement> body = statements(frame, idx);
            addChild(new Case(expression, ImmutableList.fromList(body), positionOf(x),
                commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnCatch(Catch x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ParameterDeclaration param = x.getParameterDeclaration() != null
                    ? child(frame, idx++, ParameterDeclaration.class)
                    : null;
            StatementBlock body = x.getBody() != null ? child(frame, idx, StatementBlock.class)
                    : null;
            addChild(new Catch(positionOf(x), commentsOf(x), param, body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnCcatch(Ccatch x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ParameterDeclaration parameter =
                x.hasParameterDeclaration() ? child(frame, idx++, ParameterDeclaration.class)
                        : null;
            CcatchNonstandardParameterDeclaration nonStd =
                x.hasNonStdParameterDeclaration()
                        ? child(frame, idx++, CcatchNonstandardParameterDeclaration.class)
                        : null;
            StatementBlock body = child(frame, idx, StatementBlock.class);
            addChild(new Ccatch(positionOf(x), commentsOf(x), parameter, nonStd, body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnThrow(Throw x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression expression = optionalChild(frame, 0, Expression.class);
            addChild(new Throw(expression, positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnTry(Try x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            StatementBlock body = x.getBody() != null ? child(frame, idx++, StatementBlock.class)
                    : null;
            List<Branch> branches = elements(frame, idx, Branch.class);
            addChild(new Try(x, positionOf(x), body, ImmutableList.fromList(branches)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnExec(Exec x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            StatementBlock body = x.getBody() != null ? child(frame, idx++, StatementBlock.class)
                    : null;
            List<Branch> branches = elements(frame, idx, Branch.class);
            addChild(new Exec(x, positionOf(x), body, ImmutableList.fromList(branches)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnDefault(Default x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<Statement> body = statements(frame, 0);
            addChild(new Default(ImmutableList.fromList(body), positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnFinally(Finally x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            StatementBlock body = optionalChild(frame, 0, StatementBlock.class);
            addChild(new Finally(positionOf(x), commentsOf(x), body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnInstanceof(Instanceof x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression lhs = child(frame, 0, Expression.class);
            TypeReference type = child(frame, 1, TypeReference.class);
            addChild(new Instanceof(positionOf(x), commentsOf(x), lhs, type));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnBreak(Break x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Label label = x.getLabel() != null ? child(frame, 0, Label.class) : null;
            addChild(new Break(positionOf(x), commentsOf(x), label));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnContinue(Continue x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Label label = x.getLabel() != null ? child(frame, 0, Label.class) : null;
            addChild(new Continue(positionOf(x), commentsOf(x), label));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnEnhancedFor(final EnhancedFor x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ILoopInit inits =
                x.getILoopInit() != null ? child(frame, idx++, ILoopInit.class) : null;
            IGuard guard = x.getGuard() != null ? child(frame, idx++, IGuard.class) : null;
            Statement body = x.getBody() != null ? child(frame, idx, Statement.class) : null;
            EnhancedFor enhancedFor =
                preservesPositionInfo ? new EnhancedFor(x, inits, guard, body)
                        : new EnhancedFor(PositionInfo.UNDEFINED, commentsOf(x), inits, guard,
                            body, attachedJmlOf(x));
            performActionOnLoopInvariant(x, enhancedFor);
            performActionOnLoopContract(x, enhancedFor);
            addChild(enhancedFor);
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // eee
    @Override
    public void performActionOnLabeledStatement(LabeledStatement x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            Label label = x.getLabel() != null ? child(frame, idx++, Label.class) : null;
            Statement body = optionalChild(frame, idx, Statement.class);
            if (body == null) {
                body = new EmptyStatement();
            }
            addChild(new LabeledStatement(positionOf(x), commentsOf(x), label, body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // eee
    @Override
    public void performActionOnMethodFrame(MethodFrame x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            IProgramVariable resultVar =
                x.getProgramVariable() != null ? child(frame, idx++, IProgramVariable.class) : null;
            IExecutionContext execContext = child(frame, idx++, IExecutionContext.class);
            StatementBlock body = child(frame, idx, StatementBlock.class);
            addChild(new MethodFrame(resultVar, execContext, body, positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnMethodBodyStatement(final MethodBodyStatement x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            TypeReference bodySource = child(frame, idx++, TypeReference.class);
            IProgramVariable resultVar =
                x.getResultVariable() != null ? child(frame, idx++, IProgramVariable.class) : null;
            MethodReference methodReference = child(frame, idx, MethodReference.class);
            addChild(new MethodBodyStatement(x, positionOf(x), resultVar, bodySource,
                methodReference));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnSynchronizedBlock(SynchronizedBlock x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            Expression expression =
                x.getExpression() != null ? child(frame, idx++, Expression.class) : null;
            StatementBlock body = child(frame, idx, StatementBlock.class);
            addChild(new SynchronizedBlock(x, positionOf(x), expression, body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnLoopScopeBlock(LoopScopeBlock x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            IProgramVariable indexPV =
                x.getIndexPV() != null ? child(frame, idx++, IProgramVariable.class) : null;
            StatementBlock body = child(frame, idx, StatementBlock.class);
            addChild(new LoopScopeBlock(x, positionOf(x), indexPV, body));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnSetStatement(SetStatement x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            addChild(new SetStatement(x, positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnReturn(Return x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression expression = optionalChild(frame, 0, Expression.class);
            addChild(new Return(expression, positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnParenthesizedExpression(ParenthesizedExpression x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression expr = child(frame, 0, Expression.class);
            addChild(new ParenthesizedExpression(positionOf(x), commentsOf(x), expr));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnPassiveExpression(PassiveExpression x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression expr = child(frame, 0, Expression.class);
            addChild(new PassiveExpression(positionOf(x), commentsOf(x), expr));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnTypeCast(TypeCast x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            TypeReference type = child(frame, 0, TypeReference.class);
            Expression expr = child(frame, 1, Expression.class);
            addChild(new TypeCast(positionOf(x), commentsOf(x), expr, type));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnConditional(Conditional x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression condition = child(frame, 0, Expression.class);
            Expression thenExpr = child(frame, 1, Expression.class);
            Expression elseExpr = child(frame, 2, Expression.class);
            addChild(new Conditional(positionOf(x), commentsOf(x), condition, thenExpr, elseExpr));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnNewArray(NewArray x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            TypeReference type = child(frame, 0, TypeReference.class);
            int end = frame.childCount();
            ArrayInitializer arrayInitializer = null;
            if (x.getArrayInitializer() != null) {
                arrayInitializer = child(frame, --end, ArrayInitializer.class);
            }
            List<Expression> args = expressions(frame, 1, end);
            addChild(new NewArray(positionOf(x), commentsOf(x), ImmutableList.fromList(args), type,
                x.getKeYJavaType(), x.getDimensions(), arrayInitializer));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // ppp
    @Override
    public void performActionOnNew(New x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix rp =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            TypeReference type = child(frame, idx++, TypeReference.class);
            int end = frame.childCount();
            ClassDeclaration anonymousClass = null;
            if (x.getClassDeclaration() != null) {
                anonymousClass = child(frame, --end, ClassDeclaration.class);
            }
            List<Expression> args = expressions(frame, idx, end);
            addChild(new New(positionOf(x), commentsOf(x), ImmutableList.fromList(args), type,
                anonymousClass, rp));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // ppp
    @Override
    public void performActionOnArrayReference(ArrayReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            List<Expression> inits = expressions(frame, idx);
            addChild(new ArrayReference(positionOf(x), commentsOf(x), prefix,
                ImmutableList.fromList(inits)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnMetaClassReference(MetaClassReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            TypeReference reference = child(frame, 0, TypeReference.class);
            addChild(new MetaClassReference(positionOf(x), commentsOf(x), reference));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // ppp
    @Override
    public void performActionOnSuperConstructorReference(SuperConstructorReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            List<Expression> args = expressions(frame, idx);
            addChild(new SuperConstructorReference(prefix, ImmutableList.fromList(args),
                positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnThisConstructorReference(ThisConstructorReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<Expression> args = expressions(frame, 0);
            addChild(new ThisConstructorReference(ImmutableList.fromList(args),
                positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnExecutionContext(ExecutionContext x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            TypeReference classContext =
                x.getTypeReference() != null ? child(frame, idx++, TypeReference.class) : null;
            IProgramMethod methodContext =
                x.getMethodContext() != null ? child(frame, idx++, IProgramMethod.class) : null;
            ReferencePrefix runtimeInstance =
                x.getRuntimeInstance() != null ? child(frame, idx, ReferencePrefix.class) : null;
            addChild(new ExecutionContext(positionOf(x), commentsOf(x), classContext,
                runtimeInstance, methodContext));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnSuperReference(final SuperReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, 0, ReferencePrefix.class) : null;
            addChild(new SuperReference(prefix, positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnThisReference(final ThisReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, 0, ReferencePrefix.class) : null;
            addChild(new ThisReference(positionOf(x), commentsOf(x), prefix));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnArrayLengthReference(ArrayLengthReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, 0, ReferencePrefix.class) : null;
            addChild(new ArrayLengthReference(positionOf(x), commentsOf(x), prefix));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnSwitch(Switch x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            Expression expression = child(frame, idx++, Expression.class);
            List<Branch> branches = elements(frame, idx, Branch.class);
            addChild(new Switch(positionOf(x), commentsOf(x), expression,
                ImmutableList.fromList(branches)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnClassInitializer(ClassInitializer x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            List<Modifier> modifiers = new ArrayList<>();
            for (int i = 0; i < x.getModifiers().size(); i++) {
                modifiers.add(child(frame, idx++, Modifier.class));
            }
            StatementBlock body = child(frame, idx, StatementBlock.class);
            addChild(new ClassInitializer(modifiers.toArray(new Modifier[0]), body,
                positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnArrayInitializer(final ArrayInitializer x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<Expression> children = expressions(frame, 0);
            addChild(new ArrayInitializer(positionOf(x), commentsOf(x),
                ImmutableList.fromList(children), x.getKeYJavaType(services, null)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnPackageReference(PackageReference x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            ReferencePrefix prefix =
                x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
            ProgramElementName name = child(frame, idx, ProgramElementName.class);
            addChild(new PackageReference(positionOf(x), commentsOf(x), name, prefix));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnPackageSpecification(PackageSpecification x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            PackageReference reference = child(frame, 0, PackageReference.class);
            addChild(new PackageSpecification(positionOf(x), commentsOf(x), reference));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnLocalVariableDeclaration(LocalVariableDeclaration x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            List<Modifier> modifiers = new ArrayList<>();
            for (int i = 0; i < x.getModifiers().size(); i++) {
                modifiers.add(child(frame, idx++, Modifier.class));
            }
            TypeReference type = child(frame, idx++, TypeReference.class);
            List<VariableSpecification> vars = elements(frame, idx, VariableSpecification.class);
            addChild(new LocalVariableDeclaration(positionOf(x), commentsOf(x),
                ImmutableList.fromList(modifiers), type, x.parentIsInterfaceDeclaration(),
                ImmutableList.fromList(vars)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnParameterDeclaration(ParameterDeclaration x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            int idx = 0;
            List<Modifier> modifiers = new ArrayList<>();
            for (int i = 0; i < x.getModifiers().size(); i++) {
                modifiers.add(child(frame, idx++, Modifier.class));
            }
            TypeReference type = child(frame, idx++, TypeReference.class);
            VariableSpecification var = child(frame, idx, VariableSpecification.class);
            addChild(new ParameterDeclaration(ImmutableList.of(var), positionOf(x), commentsOf(x),
                ImmutableList.fromList(modifiers), type, x.parentIsInterfaceDeclaration(),
                x.isVarArg()));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    // eee
    @Override
    public void performActionOnForUpdates(final ForUpdates x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<Expression> updates = expressions(frame, 0);
            addChild(new ForUpdates(ImmutableList.fromList(updates), positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnGuard(Guard x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression expression = child(frame, 0, Expression.class);
            addChild(new Guard(positionOf(x), commentsOf(x), expression));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnLoopInit(LoopInit x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<LoopInitializer> inits = elements(frame, 0, LoopInitializer.class);
            addChild(new LoopInit(ImmutableList.fromList(inits), positionOf(x), commentsOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnDLEmbeddedExpression(final DLEmbeddedExpression x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<Expression> children = expressions(frame, 0);
            addChild(new DLEmbeddedExpression(positionOf(x), commentsOf(x), x.getFunctionSymbol(),
                ImmutableList.fromList(children)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnBinaryOperator(BinaryOperator x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression lhs = child(frame, 0, Expression.class);
            Expression rhs = child(frame, 1, Expression.class);
            addChild(new BinaryOperator(positionOf(x), commentsOf(x), x.getKind(), lhs, rhs));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnUnaryOperator(UnaryOperator x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression child = child(frame, 0, Expression.class);
            addChild(new UnaryOperator(positionOf(x), commentsOf(x), x.getKind(), child));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnLogicFunctionalOperator(LogicFunctionalOperator x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            List<Expression> args = expressions(frame, 0);
            addChild(new LogicFunctionalOperator(positionOf(x), commentsOf(x), x.getFunction(),
                ImmutableList.fromList(args)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnUnaryAssignment(UnaryAssignment x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression sub = child(frame, 0, Expression.class);
            addChild(new UnaryAssignment(positionOf(x), commentsOf(x), x.getKind(), sub));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnBinaryAssignment(BinaryAssignment x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            Expression target = child(frame, 0, Expression.class);
            Expression expr = child(frame, 1, Expression.class);
            addChild(new BinaryAssignment(positionOf(x), commentsOf(x), x.getKind(), target, expr));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    @Override
    public void performActionOnJmlAssert(JmlAssert x) {
        ChangeFrame frame = stack.peek();
        if (frame.isChanged()) {
            addChild(new JmlAssert(x, positionOf(x)));
            changed();
        } else {
            doDefaultAction(x);
        }
    }

    /**
     * returns the position of pe2 in the virtual child array of pe1
     *
     * @param pe1
     *        A {@link NonTerminalProgramElement}
     * @param pe2
     *        A {@link ProgramElement}
     * @return pe2's position in pe1
     */
    protected static int getPosition(NonTerminalProgramElement pe1, ProgramElement pe2) {
        int n = pe1.getChildCount();
        int i = 0;
        while ((i < n) && (pe1.getChildAt(i) != pe2)) {
            i++;
        }
        return (i == n) ? -1 : i;
    }

    protected void changed() {
        stack.peek().markChanged();
    }

    protected void addToTopOfStack(@Nullable ProgramElement x) {
        stack.peek().addChild(x);
    }

    protected void addChild(@Nullable ProgramElement x) {
        stack.pop();
        addToTopOfStack(x);
    }

    protected void addChildren(ImmutableList<ProgramElement> arr) {
        stack.pop();
        stack.peek().addChildren(arr);
    }

    protected abstract class DefaultAction {
        protected final ProgramElement pe;

        protected DefaultAction(ProgramElement pe) {
            this.pe = pe;
        }

        abstract ProgramElement createNewElement(List<@Nullable ProgramElement> changeList);

        public void doAction(ProgramElement x) {
            ChangeFrame frame = stack.peek();
            if (frame.isChanged()) {
                addNewChild(frame.children());
            } else {
                doDefaultAction(x);
            }
        }

        protected void addNewChild(List<@Nullable ProgramElement> changeList) {
            addChild(createNewElement(changeList));
            changed();
        }
    }

    /**
     * Collects the transformed children of one AST node while a {@link CreatingASTVisitor} walks
     * it.
     * Child results stay in traversal order and are accessed by explicit index and type.
     */
    protected static final class ChangeFrame {

        private final ProgramElement original;
        private final PositionInfo position;
        private final List<@Nullable ProgramElement> children = new ArrayList<>();
        private boolean changed;

        /**
         * Creates a frame for the given original node.
         *
         * @param original the node being visited
         * @param position the node's original position information
         */
        public ChangeFrame(ProgramElement original, PositionInfo position) {
            this.original = original;
            this.position = position;
        }

        public ProgramElement original() {
            return original;
        }

        public PositionInfo position() {
            return position;
        }

        public void addChild(@Nullable ProgramElement child) {
            if (child != null) {
                children.add(child);
            }
        }

        public void addChildren(ImmutableList<ProgramElement> newChildren) {
            for (int i = 0; i < newChildren.size(); i++) {
                addChild(newChildren.get(i));
            }
        }

        /**
         * Returns an immutable snapshot of the child results in traversal order.
         */
        public List<@Nullable ProgramElement> children() {
            return Collections.unmodifiableList(new ArrayList<>(children));
        }

        /**
         * Returns the child at the given index if it has the expected type.
         *
         * @throws IllegalStateException if the index is out of range or the child has the wrong
         *         type
         */
        public <T extends ProgramElement> T child(int index, Class<T> type) {
            if (index < 0 || index >= children.size()) {
                throw new IllegalStateException(
                    "Expected child " + index + " of type " + type.getName()
                        + " in frame for " + original.getClass().getName() + ", but found "
                        + children.size() + " children");
            }
            ProgramElement child = children.get(index);
            if (child == null) {
                throw new IllegalStateException(
                    "Expected child " + index + " of type " + type.getName()
                        + " in frame for " + original.getClass().getName() + ", but found null");
            }
            if (!type.isInstance(child)) {
                throw new IllegalStateException(
                    "Expected child " + index + " of type " + type.getName()
                        + " in frame for " + original.getClass().getName() + ", but found "
                        + child.getClass().getName());
            }
            return type.cast(child);
        }

        /**
         * Returns the child at the given index if it is present and has the expected type; a null
         * child
         * or a missing trailing child yields null, any other mismatch throws.
         *
         * @throws IllegalStateException if the child has the wrong type
         */
        public <T extends ProgramElement> @Nullable T optionalChild(int index, Class<T> type) {
            if (index < 0 || index >= children.size()) {
                return null;
            }
            ProgramElement child = children.get(index);
            if (child == null) {
                return null;
            }
            if (!type.isInstance(child)) {
                throw new IllegalStateException(
                    "Expected child " + index + " of type " + type.getName()
                        + " in frame for " + original.getClass().getName() + ", but found "
                        + child.getClass().getName());
            }
            return type.cast(child);
        }

        public boolean isChanged() {
            return changed;
        }

        public void markChanged() {
            changed = true;
        }

        public int childCount() {
            return children.size();
        }
    }
}
