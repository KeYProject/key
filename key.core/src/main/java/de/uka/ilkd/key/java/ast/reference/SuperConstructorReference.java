/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

/**
 * Super constructor reference.
 */
public class SuperConstructorReference extends SpecialConstructorReference
        implements ReferenceSuffix {


    /**
     * The qualifier {@code q} of a call {@code q.super(...)}, or null for a call without
     * qualifier. Its value is the enclosing instance of the created object with respect to the
     * superclass (JLS 8.8.7.1).
     */
    protected final ReferencePrefix prefix;



    public SuperConstructorReference() {
        prefix = null;
    }


    /**
     * Super constructor reference.
     *
     * @param arguments
     *        an expression mutable list.
     */
    public SuperConstructorReference(Expression[] arguments) {
        super(arguments);
        this.prefix = null;
    }

    /**
     * Super constructor reference.
     *
     * @param accessPath
     *        a reference prefix.
     * @param arguments
     *        an expression mutable list.
     */
    public SuperConstructorReference(ReferencePrefix accessPath, Expression[] arguments) {
        super(arguments);
        this.prefix = accessPath;
    }


    /**
     * Super constructor reference.
     *
     * @param accessPath
     *        a reference prefix.
     * @param arguments
     *        an expression mutable list.
     */
    public SuperConstructorReference(ReferencePrefix accessPath,
            ImmutableList<Expression> arguments) {
        super(arguments);
        this.prefix = accessPath;
    }



    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes.
     * @param accessPath
     *        a ReferencePrefix of the array reference. May contain: several of
     *        Expression (as initializers of the array), Comments. Must contain: execution context
     *        MUST NOT CONTAIN: the ReferencePrefix for the accessPath because Expression and
     *        ReferencePrefix might not be disjunct.
     */
    public SuperConstructorReference(ExtList children, ReferencePrefix accessPath,
            PositionInfo pi) {
        super(children, pi);
        this.prefix = accessPath;
    }


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes.
     * @param accessPath
     *        a ReferencePrefix of the array reference. May contain: several of
     *        Expression (as initializers of the array), Comments. Must contain: execution context
     *        MUST NOT CONTAIN: the ReferencePrefix for the accessPath because Expression and
     *        ReferencePrefix might not be disjunct.
     */
    public SuperConstructorReference(ExtList children, ReferencePrefix accessPath) {
        super(children);
        this.prefix = accessPath;
    }

    /**
     * Super constructor reference.
     *
     * @param qualifier the qualifier {@code q} of {@code q.super(...)}, or null
     * @param arguments the arguments
     * @param pi the position
     * @param c the comments
     */
    public SuperConstructorReference(ReferencePrefix qualifier,
            ImmutableList<Expression> arguments, PositionInfo pi, List<Comment> c) {
        super(arguments, pi, c);
        this.prefix = qualifier;
    }


    @Override
    public ReferencePrefix getReferencePrefix() {
        return prefix;
    }


    @Override
    public SourceElement getFirstElement() {
        return (prefix == null) ? this : prefix.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (prefix == null) ? this : prefix.getFirstElementIncludingBlocks();
    }


    @Override
    public void visit(Visitor v) {
        v.performActionOnSuperConstructorReference(this);
    }
}
