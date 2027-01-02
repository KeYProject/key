/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.PosInProgram;
import de.uka.ilkd.key.logic.ProgramPrefix;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NonNull;


public class Exec extends BranchStatement implements StatementContainer, ProgramPrefix {
    private final StatementBlock body;
    private final ImmutableListArray<Branch> branches;
    private final MethodFrame innerMostMethodFrame;
    private final int prefixLength;

    public Exec(PositionInfo pi, List<Comment> comments, StatementBlock body,
            ImmutableList<Branch> branches,
            MethodFrame innerMostMethodFrame, int prefixLength) {
        super(pi, comments);
        this.body = body;
        this.branches = ImmutableList.asArray(branches);
        this.innerMostMethodFrame = innerMostMethodFrame;
        this.prefixLength = prefixLength;
    }

    /**
     * Copies the given exec statement, replacing its body and branches while preserving
     * position/comments and recomputing derived prefix information.
     *
     * @param source the statement to copy metadata from
     * @param body the new body
     * @param branches the new branches
     */
    public Exec(Exec source, StatementBlock body, ImmutableList<Branch> branches) {
        this(source, source.getPositionInfo(), body, branches);
    }

    /**
     * Copies the given exec statement with an explicit position, replacing its body and branches
     * while preserving comments and recomputing derived prefix information.
     *
     * @param source the statement to copy metadata from
     * @param position the new position information
     * @param body the new body
     * @param branches the new branches
     */
    public Exec(Exec source, PositionInfo position, StatementBlock body,
            ImmutableList<Branch> branches) {
        super(position, source.getComments().toList());
        this.body = body;
        this.branches = ImmutableList.asArray(branches);
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        this.prefixLength = info.getLength();
        this.innerMostMethodFrame = info.getInnerMostMethodFrame();
    }

    /**
     * Exec.
     *
     * @param body
     *        a statement block.
     */
    public Exec(StatementBlock body) {
        super(null, null);
        this.body = body;
        this.branches = null;
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();
    }

    /**
     * Exec.
     *
     * @param body
     *        a statement block.
     * @param branches
     *        a branch array.
     */
    public Exec(StatementBlock body, Branch[] branches) {
        super(null, null);
        this.body = body;
        this.branches = ImmutableList.asArray(branches);
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

    }

    /**
     * Exec.
     *
     * @param body
     *        a statement block.
     * @param branches
     *        a branch array.
     */
    public Exec(StatementBlock body, ImmutableList<Branch> branches) {
        super(null, null);
        this.body = body;
        this.branches = ImmutableList.asArray(branches);
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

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

    @NonNull
    @Override
    public SourceElement getFirstElement() {
        return body.getFirstElement();
    }

    @NonNull
    @Override
    public SourceElement getLastElement() {
        return getChildAt(getChildCount() - 1).getLastElement();
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    @Override
    public int getChildCount() {
        int result = 0;
        if (body != null) {
            result++;
        }
        if (branches != null) {
            result += branches.size();
        }
        return result;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds
     */
    @Override
    public ProgramElement getChildAt(int index) {
        if (body != null) {
            if (index == 0) {
                return body;
            }
            index--;
        }
        if (branches != null) {
            return branches.get(index);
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

    @Override
    public int getStatementCount() {
        return (body != null) ? 1 : 0;
    }

    /**
     * Return the statement at the specified index in this node's "virtual" statement array.
     *
     * @param index
     *        an index for a statement.
     * @return the statement with the given index.
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds.
     */
    @Override
    public Statement getStatementAt(int index) {
        if (body != null && index == 0) {
            return body;
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get the number of branches in this container.
     *
     * @return the number of branches.
     */
    @Override
    public int getBranchCount() {
        return (branches != null) ? branches.size() : 0;
    }

    /**
     * Return the branch at the specified index in this node's "virtual" branch array.
     *
     * @param index
     *        an index for a branch.
     * @return the branch with the given index.
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds.
     */
    @Override
    public Branch getBranchAt(int index) {
        if (branches != null) {
            return branches.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Return the branch array wrapper
     *
     * @return the array wrapper of the branches
     */
    public ImmutableList<Branch> getBranchList() {
        return branches;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    @Override
    public void visit(Visitor v) {
        v.performActionOnExec(this);
    }

    @Override
    public PosInProgram getFirstActiveChildPos() {
        return body.isEmpty() ? PosInProgram.TOP : PosInProgram.ZERO_ZERO;
    }
}
