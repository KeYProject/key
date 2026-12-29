/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.ExpressionContainer;
import de.uka.ilkd.key.java.ast.JavaNonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

public class ForUpdates extends JavaNonTerminalProgramElement
        implements ExpressionContainer, IForUpdates {

    final ImmutableListArray<Expression> updates;

    public ForUpdates(ImmutableList<Expression> exprarr) {
        updates = ImmutableList.asArray(exprarr);
    }

    public ForUpdates(ExtList ups, PositionInfo pos) {
        super(pos);
        Expression[] exps = new Expression[ups.size()];
        for (int i = 0; i < exps.length; i++) {
            exps[i] = (Expression) ups.get(i);
        }
        updates = ImmutableList.asArray(exps);
    }

    /**
     * Creates a loop update container with explicit metadata.
     *
     * @param exprarr the updates
     * @param pi the position information
     * @param comments the comments
     */
    public ForUpdates(ImmutableList<Expression> exprarr, PositionInfo pi, List<Comment> comments) {
        super(pi, comments);
        updates = ImmutableList.asArray(exprarr);
    }

    /**
     * Copies the given loop update container, replacing its updates while preserving position and
     * comments.
     *
     * @param source the container to copy metadata from
     * @param exprarr the new updates
     */
    public ForUpdates(ForUpdates source, ImmutableList<Expression> exprarr) {
        this(exprarr, source.getPositionInfo(), List.of(source.getComments()));
    }


    /**
     * Get the number of expressions in this container.
     *
     * @return the number of expressions.
     */
    public int getExpressionCount() {
        return updates.size();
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
        return updates.get(index);
    }

    public int size() {
        return getExpressionCount();
    }

    public ImmutableList<Expression> getUpdates() {
        return updates;
    }

    public void visit(Visitor v) {
        v.performActionOnForUpdates(this);
    }

    public int getChildCount() {
        return getExpressionCount();
    }

    public ProgramElement getChildAt(int index) {
        return getExpressionAt(index);
    }

}
