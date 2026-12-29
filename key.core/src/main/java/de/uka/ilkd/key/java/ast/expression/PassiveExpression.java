/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;


/**
 * Marks an active statement as inactive.
 */
public class PassiveExpression extends ParenthesizedExpression {

    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. In this case the order of
     *        the children is IMPORTANT. May contain: several of Expression (should be one, the
     *        first is taken as parenthesized expression), Comments
     */
    public PassiveExpression(ExtList children) {
        super(children);
    }

    public PassiveExpression(Expression child) {
        super(child);
    }

    public PassiveExpression(PositionInfo pi, List<Comment> c, Expression accept) {
        super(pi, c, accept);
    }

    /**
     * Copies the given passive expression, replacing its child while preserving position and
     * comments.
     *
     * @param source the expression to copy metadata from
     * @param expr the new child expression
     */
    public PassiveExpression(PassiveExpression source, Expression expr) {
        this(source.getPositionInfo(), List.of(source.getComments()), expr);
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnPassiveExpression(this);
    }
}
