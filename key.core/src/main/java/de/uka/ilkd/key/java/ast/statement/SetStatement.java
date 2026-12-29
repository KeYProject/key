/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.nparser.KeyAst.SetStatementContext;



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
     * The parser context of the statement produced during parsing.
     */
    private final SetStatementContext context;

    /** Constructor used in recoderext */
    public SetStatement(SetStatementContext context, PositionInfo positionInfo) {
        super(positionInfo);
        this.context = context;
    }

    /** Constructor used when cloning */
    public SetStatement(SetStatement copyFrom) {
        this(copyFrom.context, copyFrom.getPositionInfo());
    }

    /**
     * Copies the given set statement with an explicit position and comments.
     *
     * @param copyFrom the statement to copy metadata from
     * @param position the new position information
     * @param comments the comments
     */
    public SetStatement(SetStatement copyFrom, PositionInfo position, List<Comment> comments) {
        super(position, comments);
        this.context = copyFrom.context;
    }


    /**
     * Removes the attached parser context from this set statement
     *
     * @return the parser context that was attached
     */
    public SetStatementContext getParserContext() {
        return context;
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
