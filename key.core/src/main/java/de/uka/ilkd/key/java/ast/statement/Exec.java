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

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class Exec extends BranchStatement implements StatementContainer, ProgramPrefix {
    private final @Nullable StatementBlock body;
    private final ImmutableListArray<Branch> branches;
    private final @Nullable MethodFrame innerMostMethodFrame;
    private final int prefixLength;

    public Exec(PositionInfo pi, List<Comment> comments, StatementBlock body,
            ImmutableList<Branch> branches,
            @Nullable MethodFrame innerMostMethodFrame, int prefixLength) {
        super(pi, comments);
        this.body = body;
        this.branches = ImmutableList.asArray(branches);
        this.innerMostMethodFrame = innerMostMethodFrame;
        this.prefixLength = prefixLength;
    }

    /**
     * Exec.
     * <p>
     * The {@code computeEssentials(this)} call hands the partially constructed instance to a
     * read-only utility that traverses the prefix chain without retaining it; the EISOP
     * initialization check treats this as a {@code this}-escape and is suppressed scoped.
     *
     * @param body
     *        a statement block.
     */
    @SuppressWarnings("argument.type.incompatible")
    public Exec(StatementBlock body) {
        super(null, null);
        this.body = body;
        // empty default: an exec may legitimately have no branches
        this.branches = ImmutableList.asArray(new Branch[0]);
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();
    }

    /**
     * Exec.
     * <p>
     * The {@code computeEssentials(this)} call hands the partially constructed instance to a
     * read-only utility that traverses the prefix chain without retaining it; the EISOP
     * initialization check treats this as a {@code this}-escape and is suppressed scoped.
     *
     * @param body
     *        a statement block.
     * @param branches
     *        a branch array.
     */
    @SuppressWarnings("argument.type.incompatible")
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
     * <p>
     * The {@code computeEssentials(this)} call hands the partially constructed instance to a
     * read-only utility that traverses the prefix chain without retaining it; the EISOP
     * initialization check treats this as a {@code this}-escape and is suppressed scoped.
     *
     * @param body
     *        a statement block.
     * @param branches
     *        a branch array.
     */
    @SuppressWarnings("argument.type.incompatible")
    public Exec(StatementBlock body, ImmutableList<Branch> branches) {
        super(null, null);
        this.body = body;
        this.branches = ImmutableList.asArray(branches);
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

    }

    /**
     * Exec.
     * <p>
     * The {@code computeEssentials(this)} call hands the partially constructed instance to a
     * read-only utility that traverses the prefix chain without retaining it; the EISOP
     * initialization check treats this as a {@code this}-escape and is suppressed scoped.
     *
     * @param children
     *        a list with all children
     */
    @SuppressWarnings("argument.type.incompatible")
    public Exec(ExtList children) {
        super(children);
        this.body = children.get(StatementBlock.class);
        this.branches =
            ImmutableList.asArray(children.collect(Branch.class));
        ProgramPrefixUtil.ProgramPrefixInfo info = ProgramPrefixUtil.computeEssentials(this);
        prefixLength = info.getLength();
        innerMostMethodFrame = info.getInnerMostMethodFrame();

    }

    @Override
    public boolean hasNextPrefixElement() {
        return !java.util.Objects.requireNonNull(body).isEmpty()
                && body.getStatementAt(0) instanceof ProgramPrefix;
    }

    @Override
    public ProgramPrefix getNextPrefixElement() {
        if (hasNextPrefixElement()) {
            return (ProgramPrefix) java.util.Objects.requireNonNull(body).getStatementAt(0);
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
    public @Nullable MethodFrame getInnerMostMethodFrame() {
        return innerMostMethodFrame;
    }

    @Override
    public ImmutableList<ProgramPrefix> getPrefixElements() {
        return StatementBlock
                .computePrefixElements(java.util.Objects.requireNonNull(body).getBody(), this);
    }

    @Override
    public SourceElement getFirstElement() {
        return java.util.Objects.requireNonNull(body).getFirstElement();
    }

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
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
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
        return java.util.Objects.requireNonNull(body).isEmpty() ? PosInProgram.TOP
                : PosInProgram.ZERO_ZERO;
    }
}
