/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Super reference.
 *
 */

@NullMarked
public class SuperReference extends JavaNonTerminalProgramElement implements Reference, Expression,
        ReferencePrefix, ReferenceSuffix, ExpressionContainer, TypeReferenceContainer {

    /**
     * Access path.
     */
    private final @Nullable ReferencePrefix prefix;


    /**
     * Super reference.
     */
    public SuperReference() {
        prefix = null;
    }

    /**
     * Super reference.
     *
     * @param accessPath
     *        a reference expression.
     */
    public SuperReference(ReferencePrefix accessPath) {
        this.prefix = accessPath;
    }

    public SuperReference(@Nullable ReferencePrefix accessPath, PositionInfo pi, List<Comment> c) {
        super(pi, c);
        this.prefix = accessPath;
    }

    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes.
     */
    public SuperReference(ExtList children) {
        prefix = children.get(ReferencePrefix.class);
    }


    public SourceElement getFirstElement() {
        return (prefix == null) ? this : prefix.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (prefix == null) ? this : prefix.getFirstElementIncludingBlocks();
    }

    /**
     * Get reference prefix.
     *
     * @return the reference prefix.
     */

    public @Nullable ReferencePrefix getReferencePrefix() {
        return prefix;
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    public int getChildCount() {
        int count = 0;
        if (prefix != null) {
            count++;
        }
        return count;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @exception ArrayIndexOutOfBoundsException
     *            if <tt>index</tt> is out of bounds
     */
    public ProgramElement getChildAt(int index) {
        if (prefix != null) {
            if (index == 0) {
                return prefix;
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get the number of expressions in this container.
     *
     * @return the number of expressions.
     */

    public int getExpressionCount() {
        return (prefix instanceof Expression) ? 1 : 0;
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
        if (prefix instanceof Expression && index == 0) {
            return (Expression) prefix;
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    /**
     * Get the number of type references in this container.
     *
     * @return the number of type references.
     */
    public int getTypeReferenceCount() {
        return (prefix instanceof TypeReference) ? 1 : 0;
    }

    /*
     * Return the type reference at the specified index in this node's "virtual" type reference
     * array.
     *
     * @param index an index for a type reference.
     *
     * @return the type reference with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */

    public TypeReference getTypeReferenceAt(int index) {
        if ((prefix instanceof TypeReference) && index == 0) {
            return (TypeReference) prefix;
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnSuperReference(this);
    }

    public ReferencePrefix setReferencePrefix(ReferencePrefix r) {
        return this;
    }

    /**
     * Returns the type that is searched for the accessed member (JLS 15.12.1). For
     * {@code T.super} it is T if T is an interface, and the superclass of T otherwise. For
     * {@code super} it is the superclass of the class of {@code ec}.
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public KeYJavaType getKeYJavaType(Services javaServ, @Nullable ExecutionContext ec) {
        final KeYJavaType type =
            (prefix instanceof TypeReference t ? t
                    : java.util.Objects.requireNonNull(ec).getTypeReference()).getKeYJavaType();
        return prefix != null
                && javaServ.getJavaInfo().isInterface(java.util.Objects.requireNonNull(type)) ? type
                        : javaServ.getJavaInfo()
                                .getSuperclass(java.util.Objects.requireNonNull(type));
    }

}
