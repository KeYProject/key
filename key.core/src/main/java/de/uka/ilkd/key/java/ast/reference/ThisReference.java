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

/**
 * A reference to the current object. "this" can be prefixed by a type reference (to resolve
 * ambiguities with inner classes).
 */

public class ThisReference extends JavaNonTerminalProgramElement
        implements Reference, Expression, ReferencePrefix, ReferenceSuffix, TypeReferenceContainer {

    /**
     * Prefix.
     */
    private final ReferencePrefix prefix;


    /**
     * This reference.
     */
    public ThisReference() {
        prefix = null;
    }

    /**
     * This reference.
     *
     * @param outer
     *        a type reference.
     */
    public ThisReference(TypeReference outer) {
        prefix = outer;
    }

    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: a TypeReference
     *        (as reference for the ThisReference) Comments
     */
    public ThisReference(ExtList children) {
        super(children);
        prefix = children.get(TypeReference.class);
    }

    public ThisReference(PositionInfo pi, List<Comment> c, ReferencePrefix o) {
        super(pi, c);
        prefix = o;
    }

    /**
     * Copies the given this-reference, replacing its prefix while preserving position and comments.
     *
     * @param source the reference to copy metadata from
     * @param o the new prefix
     */
    public ThisReference(ThisReference source, ReferencePrefix o) {
        this(source.getPositionInfo(), List.of(source.getComments()), o);
    }


    public SourceElement getFirstElement() {
        return (prefix == null) ? this : prefix.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (prefix == null) ? this : prefix.getFirstElementIncludingBlocks();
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
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds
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
     * Get reference prefix.
     *
     * @return the reference prefix.
     */
    public ReferencePrefix getReferencePrefix() {
        return prefix;
    }

    /**
     * Get the number of type references in this container.
     *
     * @return the number of type references.
     */
    public int getTypeReferenceCount() {
        return (prefix != null) ? 1 : 0;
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
        if (prefix instanceof TypeReference && index == 0) {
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
        v.performActionOnThisReference(this);
    }

    public ReferencePrefix setReferencePrefix(ReferencePrefix r) {
        return this;
    }

    /**
     * Returns the type of this reference. The type of a qualified this {@code T.this} is the class
     * {@code T} (JLS 15.8.4). The type of an unqualified this is the class of the execution
     * context.
     *
     * @param javaServ the services
     * @param ec the execution context of this reference
     * @return the type of this reference
     */
    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        if (prefix instanceof TypeReference qualifier) {
            return qualifier.getKeYJavaType();
        }
        return ec.getTypeReference().getKeYJavaType();
    }

}
