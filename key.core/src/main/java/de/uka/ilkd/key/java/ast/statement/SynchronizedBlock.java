/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.MetaClassReference;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.PosInProgram;
import de.uka.ilkd.key.logic.ProgramPrefix;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.key_project.util.collection.ImmutableList;

/**
 * Synchronized block.
 */

public class SynchronizedBlock extends JavaStatement
        implements StatementContainer, ExpressionContainer, ProgramPrefix {

    /**
     * Expression.
     */

    protected final Expression expression;

    /**
     * Body.
     */

    protected final StatementBlock body;

    private final MethodFrame innerMostMethodFrame;

    private final int prefixLength;



    /**
     * Synchronized block.
     *
     * @param body
     *        a statement block.
     */

    public SynchronizedBlock(StatementBlock body) {
        this.body = body;
        this.expression = null;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

    }

    /**
     * Synchronized block.
     *
     * @param e
     *        an expression.
     * @param body
     *        a statement block.
     */

    public SynchronizedBlock(Expression e, StatementBlock body) {
        expression = e;
        this.body = body;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

    }

    public SynchronizedBlock(PositionInfo pi, List<Comment> c, Expression expr, StatementBlock body,
            MethodFrame innerMostMethodFrame, int prefixLength) {
        super(pi, c);
        this.expression = expr;
        this.body = body;
        this.innerMostMethodFrame = innerMostMethodFrame;
        this.prefixLength = prefixLength;
    }

    /**
     * Copies the given synchronized block, replacing its expression and body while preserving
     * position/comments and recomputing derived prefix information.
     *
     * @param source the block to copy metadata from
     * @param expr the new monitor expression
     * @param body the new body
     */
    public SynchronizedBlock(SynchronizedBlock source, Expression expr, StatementBlock body) {
        this(source, source.getPositionInfo(), expr, body);
    }

    /**
     * Copies the given synchronized block with an explicit position, replacing its expression and
     * body while preserving comments and recomputing derived prefix information.
     *
     * @param source the block to copy metadata from
     * @param position the new position information
     * @param expr the new monitor expression
     * @param body the new body
     */
    public SynchronizedBlock(SynchronizedBlock source, PositionInfo position, Expression expr,
            StatementBlock body) {
        super(position, source.getComments().toList());
        this.expression = expr;
        this.body = body;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        this.prefixLength = info.getLength();
        this.innerMostMethodFrame = info.getInnerMostMethodFrame();
    }

    @Override
    public boolean hasNextPrefixElement() {
        return !body.isEmpty() && body.getStatementAt(0) instanceof ProgramPrefix;
    }

    @Override
    public ProgramPrefix getNextPrefixElement() {
        if (hasNextPrefixElement()) {
            return (ProgramPrefix) body.getStatementAt(0);
        } else {
            throw new IndexOutOfBoundsException("No next prefix element " + this);
        }
    }

    @Override
    public ProgramPrefix getLastPrefixElement() {
        return hasNextPrefixElement() ? getNextPrefixElement().getLastPrefixElement() : this;
    }

    @Override
    public int getPrefixLength() {
        return prefixLength;
    }

    @Override
    public MethodFrame getInnerMostMethodFrame() {
        return innerMostMethodFrame;
    }

    @Override
    public ImmutableList<ProgramPrefix> getPrefixElements() {
        return StatementBlock.computePrefixElements(body.getBody(), this);
    }

    /**
     * The method checks whether the expression in the synchronized prefix is either a local
     * variable or a meta class reference (as local variables of this type are not supported by KeY,
     * see return value for {@link MetaClassReference#getKeYJavaType(Services, ExecutionContext)}.
     *
     * @return true iff the above stated condition holds.
     */
    private boolean expressionWithoutSideffects() {
        return (expression instanceof ProgramVariable && !((ProgramVariable) expression).isMember())
                || (expression instanceof MetaClassReference);
    }

    public PosInProgram getFirstActiveChildPos() {
        return getStatementCount() == 0 ? PosInProgram.TOP
                : (expressionWithoutSideffects()
                        ? PosInProgram.TOP.down(getChildCount() - 1).down(0)
                        : PosInProgram.ONE);
    }

    /**
     * Get the number of expressions in this container.
     *
     * @return the number of expressions.
     */

    public int getExpressionCount() {
        return (expression != null) ? 1 : 0;
    }

    /*
     * Return the expression at the specified index in this node's "virtual" expression array.
     *
     * @param index an index for an expression.
     *
     * @return the expression with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */

    public Expression getExpressionAt(int index) {
        if (expression != null && index == 0) {
            return expression;
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    /**
     * Get expression.
     *
     * @return the expression.
     */

    public Expression getExpression() {
        return expression;
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (expression != null) {
            result++;
        }
        if (body != null) {
            result++;
        }
        return result;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @exception ArrayIndexOutOfBoundsException
     *            if <tt>index</tt> is out of bounds
     */

    public ProgramElement getChildAt(int index) {
        if (expression != null) {
            if (index == 0) {
                return expression;
            }
            index--;
        }
        if (body != null) {
            if (index == 0) {
                return body;
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get body.
     *
     * @return the statement block.
     */

    public StatementBlock getBody() {
        return body;
    }


    /**
     * Get the number of statements in this container.
     *
     * @return the number of statements.
     */

    public int getStatementCount() {
        return (body != null) ? 1 : 0;
    }

    /*
     * Return the statement at the specified index in this node's "virtual" statement array.
     *
     * @param index an index for a statement.
     *
     * @return the statement with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */

    public Statement getStatementAt(int index) {
        if (body != null && index == 0) {
            return body;
        }
        throw new ArrayIndexOutOfBoundsException();
    }



    public SourceElement getFirstElement() {
        return body.getFirstElement();
    }


    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnSynchronizedBlock(this);
    }
}
