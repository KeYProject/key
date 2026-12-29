/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;


/**
 * This constructor reference.
 */
public class ThisConstructorReference extends SpecialConstructorReference {

    /**
     * This constructor reference.
     */
    public ThisConstructorReference() {
        super();
    }


    /**
     * This constructor reference.
     *
     * @param arguments
     *        an expression mutable list.
     */
    public ThisConstructorReference(Expression[] arguments) {
        super(arguments);
    }


    /**
     * This constructor reference.
     *
     * @param arguments
     *        an expression mutable list.
     */
    public ThisConstructorReference(ImmutableList<Expression> arguments) {
        super(arguments);
    }

    /**
     * This constructor reference.
     *
     * @param arguments
     *        an expression mutable list.
     */
    public ThisConstructorReference(ImmutableList<Expression> arguments, PositionInfo pi,
            List<Comment> comments) {
        super(arguments, pi, comments);
    }

    /**
     * Copies the given this-constructor reference, replacing its arguments while preserving
     * position and comments.
     *
     * @param source the reference to copy metadata from
     * @param arguments the new arguments
     */
    public ThisConstructorReference(ThisConstructorReference source,
            ImmutableList<Expression> arguments) {
        this(arguments, source.getPositionInfo(), List.of(source.getComments()));
    }


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: several of
     *        Expression (as initializers of the array), Comments Must contain: execution context
     */
    public ThisConstructorReference(ExtList children) {
        super(children);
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
        v.performActionOnThisConstructorReference(this);
    }


    @Override
    public ReferencePrefix getReferencePrefix() {
        return null;
    }
}
