/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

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
    public SuperConstructorReference(@Nullable ReferencePrefix qualifier,
            ImmutableList<Expression> arguments, PositionInfo pi, List<Comment> c) {
        super(arguments, pi, c);
        this.prefix = qualifier;
    }

    /**
     * Copies the given super constructor reference, replacing its qualifier and arguments while
     * preserving position and comments.
     *
     * @param source the reference to copy metadata from
     * @param qualifier the new qualifier, or null
     * @param arguments the new constructor arguments
     */
    public SuperConstructorReference(SuperConstructorReference source,
            @Nullable ReferencePrefix qualifier, ImmutableList<Expression> arguments) {
        this(qualifier, arguments, source.getPositionInfo(), List.of(source.getComments()));
    }


    @Override
    public ReferencePrefix getReferencePrefix() {
        return prefix;
    }

    /**
     * Returns the number of children. The children are the qualifier, if there is one, followed
     * by the arguments.
     */
    @Override
    public int getChildCount() {
        return (prefix == null ? 0 : 1) + super.getExpressionCount();
    }

    @Override
    public ProgramElement getChildAt(int index) {
        if (prefix != null) {
            if (index == 0) {
                return prefix;
            }
            index--;
        }
        return super.getChildAt(index);
    }

    /**
     * Returns the number of expressions. The expressions are the qualifier, if it is an
     * expression, followed by the arguments.
     */
    @Override
    public int getExpressionCount() {
        return (prefix instanceof Expression ? 1 : 0) + super.getExpressionCount();
    }

    @Override
    public Expression getExpressionAt(int index) {
        if (prefix instanceof Expression qualifier) {
            if (index == 0) {
                return qualifier;
            }
            index--;
        }
        return super.getExpressionAt(index);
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
