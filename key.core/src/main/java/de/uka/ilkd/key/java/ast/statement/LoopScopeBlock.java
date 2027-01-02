/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
// This file is part of KeY - Integrated Deductive Software Design
//
// Copyright (C) 2001-2011 Universitaet Karlsruhe (TH), Germany
// Universitaet Koblenz-Landau, Germany
// Chalmers University of Technology, Sweden
// Copyright (C) 2011-2014 Karlsruhe Institute of Technology, Germany
// Technical University Darmstadt, Germany
// Chalmers University of Technology, Sweden
//
// The KeY system is protected by the GNU General
// Public License. See LICENSE.TXT for details.
//

package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.PosInProgram;
import de.uka.ilkd.key.logic.ProgramPrefix;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * Loop scope block. TODO
 *
 * @author Dominic Scheurer
 */
public final class LoopScopeBlock extends JavaStatement
        implements StatementContainer, ExpressionContainer, ProgramPrefix {

    @Nullable
    private final IProgramVariable indexPV;
    @NonNull
    private final StatementBlock body;
    private final MethodFrame innerMostMethodFrame;
    private final int prefixLength;

    public LoopScopeBlock(PositionInfo pi, List<Comment> comments, IProgramVariable indexPV,
            StatementBlock body, MethodFrame innerMostMethodFrame, int prefixLength) {
        super(pi, comments);
        this.indexPV = indexPV;
        this.body = body;
        this.innerMostMethodFrame = innerMostMethodFrame;
        this.prefixLength = prefixLength;
    }

    /**
     * Copies the given loop scope block, replacing its index variable and body while preserving
     * position/comments and recomputing derived prefix information.
     *
     * @param source the block to copy metadata from
     * @param indexPV the new index variable, or null
     * @param body the new body
     */
    public LoopScopeBlock(LoopScopeBlock source, @Nullable IProgramVariable indexPV,
            StatementBlock body) {
        this(source, source.getPositionInfo(), indexPV, body);
    }

    /**
     * Copies the given loop scope block with an explicit position, replacing its index variable and
     * body while preserving comments and recomputing derived prefix information.
     *
     * @param source the block to copy metadata from
     * @param position the new position information
     * @param indexPV the new index variable, or null
     * @param body the new body
     */
    public LoopScopeBlock(LoopScopeBlock source, PositionInfo position,
            @Nullable IProgramVariable indexPV, StatementBlock body) {
        super(position, source.getComments().toList());
        this.indexPV = indexPV;
        this.body = body;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        this.prefixLength = info.getLength();
        this.innerMostMethodFrame = info.getInnerMostMethodFrame();
    }

    public LoopScopeBlock(StatementBlock body) {
        super((PositionInfo) null, null);
        this.body = body;
        this.indexPV = null;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil
                .computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();
    }

    /**
     * creates a loop-scope block
     *
     * @param iProgramVariable
     *        the IProgramVariable to indicate whether the scope should be left
     *        or continuued
     * @param body
     *        the StatementBlock inside the loop scope (the actual loop body)
     */
    public LoopScopeBlock(IProgramVariable iProgramVariable, StatementBlock body) {
        super((PositionInfo) null, null);
        this.indexPV = iProgramVariable;
        this.body = body;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

    }

    @Override
    public boolean hasNextPrefixElement() {
        return !body.isEmpty()
                && body.getStatementAt(0) instanceof ProgramPrefix;
    }

    @Override
    public ProgramPrefix getNextPrefixElement() {
        if (hasNextPrefixElement()) {
            return (ProgramPrefix) body.getStatementAt(0);
        } else {
            throw new IndexOutOfBoundsException(
                "No next prefix element " + this);
        }
    }

    @Override
    public ProgramPrefix getLastPrefixElement() {
        return hasNextPrefixElement()
                ? getNextPrefixElement().getLastPrefixElement()
                : this;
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

    @Override
    public PosInProgram getFirstActiveChildPos() {
        return getStatementCount() == 0 ? PosInProgram.TOP
                : PosInProgram.TOP.down(this.getChildCount() - 1).down(0);
    }

    /**
     * Get the number of expressions in this container.
     *
     * @return the number of expressions.
     */
    @Override
    public int getExpressionCount() {
        return (indexPV != null) ? 1 : 0;
    }

    /**
     * Return the expression at the specified index in this node's "virtual"
     * expression array.
     *
     * @param index
     *        an index for an expression.
     * @return the expression with the given index.
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds.
     */
    @Override
    public Expression getExpressionAt(int index) {
        if (indexPV != null && index == 0) {
            return (ProgramVariable) indexPV; // XXX This cast may fail...
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get expression.
     *
     * @return the expression.
     */
    public IProgramVariable getIndexPV() {
        return indexPV;
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    @Override
    public int getChildCount() {
        int result = 0;
        if (indexPV != null)
            result++;
        result++;
        return result;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child
     * array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds
     */
    @Override
    public ProgramElement getChildAt(int index) {
        if (indexPV != null) {
            if (index == 0)
                return indexPV;
            index--;
        }
        if (index == 0)
            return body;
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
    @Override
    public int getStatementCount() {
        return !body.isEmpty() ? 1 : 0;
    }

    /**
     * Return the statement at the specified index in this node's "virtual"
     * statement array.
     *
     * @param index
     *        an index for a statement.
     * @return the statement with the given index.
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds.
     */
    @Override
    public Statement getStatementAt(int index) {
        if (index == 0) {
            return body;
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    @NonNull
    @Override
    public SourceElement getFirstElement() {
        return body.getFirstElement();
    }

    /**
     * Calls the corresponding method of a visitor in order to perform some
     * action/transformation on this element
     *
     * @param v
     *        the Visitor
     */
    @Override
    public void visit(Visitor v) {
        v.performActionOnLoopScopeBlock(this);
    }
}
