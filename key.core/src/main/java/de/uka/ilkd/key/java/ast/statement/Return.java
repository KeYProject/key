/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;

/**
 * Return.
 *
 */

public class Return extends ExpressionJumpStatement {


    /**
     * Expression jump statement.
     *
     * @param expr
     *        an Expression used to jump
     */
    public Return(Expression expr) {
        super(expr);
    }

    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: an Expression
     *        (as expression of the ExpressionJumpStatement), Comments
     */
    public Return(ExtList children) {
        super(children);
    }

    public Return(Expression expr, PositionInfo pi, List<Comment> comments) {
        super(expr, pi, comments);
    }

    /**
     * Copies the given return statement, replacing its expression while preserving position and
     * comments.
     *
     * @param source the statement to copy metadata from
     * @param expression the new returned expression
     */
    public Return(Return source, Expression expression) {
        this(expression, source.getPositionInfo(), List.of(source.getComments()));
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnReturn(this);
    }
}
