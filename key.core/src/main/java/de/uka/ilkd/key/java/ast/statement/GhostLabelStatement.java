/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.visitor.Visitor;

/**
 * A JML ghost label statement, such as {@code //@ label_name:}. It marks a program point for
 * labeled JML old expressions and has no effect on the Java control flow.
 */
public class GhostLabelStatement extends JavaStatement {
    private final String label;

    /**
     * Creates a ghost label statement.
     *
     * @param label the ghost label name
     * @param positionInfo the source position
     */
    public GhostLabelStatement(String label, PositionInfo positionInfo) {
        super(positionInfo);
        this.label = label;
    }

    /**
     * Copy constructor.
     *
     * @param copyFrom the statement to copy
     */
    public GhostLabelStatement(GhostLabelStatement copyFrom) {
        this(copyFrom.label, copyFrom.getPositionInfo());
    }

    /**
     * Returns the ghost label name.
     */
    public String getLabel() {
        return label;
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnGhostLabelStatement(this);
    }

    @Override
    public int getChildCount() {
        return 0;
    }

    @Override
    public ProgramElement getChildAt(int index) {
        throw new IndexOutOfBoundsException("GhostLabelStatement has no program children");
    }

    @Override
    protected int computeHashCode() {
        return System.identityHashCode(this);
    }
}
