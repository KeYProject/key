/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.visitor.Visitor;

import com.github.javaparser.ast.expr.AssignExpr;



/**
 * JML set statement
 *
 * @author Julian Wiesler
 */
public class SetStatement extends JavaStatement {

    /**
     * The target of the assignment as a term. Either a heap access for a ghost field
     * or a ghost variable.
     */
    public static int INDEX_TARGET = 0;

    /**
     * The value of the assignment as a term.
     */
    public static int INDEX_VALUE = 1;

    /**
     * The assignment performed by this statement.
     */
    private final AssignExpr assignment;

    /**
     * Creates a set statement for the given assignment.
     *
     * @param assignment the assignment
     * @param positionInfo the source position
     */
    public SetStatement(AssignExpr assignment, PositionInfo positionInfo) {
        super(positionInfo);
        this.assignment = assignment;
    }

    /**
     * Constructor used when cloning.
     *
     * @param copyFrom the statement to copy
     */
    public SetStatement(SetStatement copyFrom) {
        this(copyFrom.assignment, copyFrom.getPositionInfo());
    }

    /**
     * Returns the assignment performed by this statement.
     *
     * @return the assignment
     */
    public AssignExpr getAssignment() {
        return assignment;
    }


    /** {@inheritDoc} */
    @Override
    public void visit(Visitor v) {
        v.performActionOnSetStatement(this);
    }

    @Override
    public int getChildCount() {
        return 0;
    }

    @Override
    public ProgramElement getChildAt(int index) {
        throw new IndexOutOfBoundsException("SetStatement has no program children");
    }

    @Override
    protected int computeHashCode() {
        return System.identityHashCode(this);
    }
}
