/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.ExpressionContainer;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.jspecify.annotations.Nullable;


public class Assert extends JavaStatement implements ExpressionContainer {

    private final Expression condition;
    private final @Nullable Expression message;

    public Assert(Expression condition, Expression message, PositionInfo pos) {
        super(pos);
        assert condition != null;
        this.condition = condition;
        this.message = message;
    }

    /**
     * Creates an assert statement with explicit metadata.
     *
     * @param pi the position information
     * @param comments the comments
     * @param condition the asserted condition
     * @param message the optional message expression
     */
    public Assert(PositionInfo pi, List<Comment> comments, Expression condition,
            @Nullable Expression message) {
        super(pi, comments);
        assert condition != null;
        this.condition = condition;
        this.message = message;
    }

    /**
     * Copies the given assert statement, replacing its condition, message, and position while
     * preserving comments.
     *
     * @param source the statement to copy metadata from
     * @param condition the new condition
     * @param message the new message, or null
     * @param pos the new position information
     */
    public Assert(Assert source, Expression condition, @Nullable Expression message,
            PositionInfo pos) {
        this(pos, source.getComments().toList(), condition, message);
    }


    public Expression getExpressionAt(int index) {
        if (index == 0) {
            return condition;
        }
        index--;
        if (index == 0) {
            if (message != null) {
                return message;
            }
        }
        throw new IndexOutOfBoundsException();
    }

    public int getExpressionCount() {
        return message == null ? 1 : 2;
    }

    public ProgramElement getChildAt(int index) {
        return getExpressionAt(index);
    }

    public int getChildCount() {
        return getExpressionCount();
    }

    public void visit(Visitor v) {
        v.performActionOnAssert(this);
    }

    public Expression getCondition() {
        return condition;
    }

    public Expression getMessage() {
        return message;
    }
}
