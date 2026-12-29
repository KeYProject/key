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
 * Meta class reference.
 *
 */

public class MetaClassReference extends JavaNonTerminalProgramElement
        implements Reference, Expression, ReferencePrefix, ReferenceSuffix, TypeReferenceContainer {

    /**
     * Type reference.
     */
    protected final TypeReference typeReference;

    /**
     * Meta class reference.
     */
    public MetaClassReference() {
        typeReference = null;
    }

    /**
     * Meta class reference.
     *
     * @param reference
     *        a type reference.
     */
    public MetaClassReference(TypeReference reference) {
        typeReference = reference;
    }

    public MetaClassReference(PositionInfo pi, List<Comment> c, TypeReference reference) {
        super(pi, c);
        typeReference = reference;
    }

    /**
     * Copies the given meta-class reference, replacing its type reference while preserving
     * position and comments.
     *
     * @param source the reference to copy metadata from
     * @param reference the new type reference
     */
    public MetaClassReference(MetaClassReference source, TypeReference reference) {
        this(source.getPositionInfo(), List.of(source.getComments()), reference);
    }

    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: a TypeReference
     *        (as reference for the meta class), Comments
     */
    public MetaClassReference(ExtList children) {
        super(children);
        typeReference = children.get(TypeReference.class);
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    public int getChildCount() {
        return (typeReference != null) ? 1 : 0;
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
        if (typeReference != null) {
            if (index == 0) {
                return typeReference;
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
        return typeReference;
    }

    /**
     * Get the number of type references in this container.
     *
     * @return the number of type references.
     */
    public int getTypeReferenceCount() {
        return (typeReference != null) ? 1 : 0;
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
        if (typeReference != null && index == 0) {
            return typeReference;
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get type reference.
     *
     * @return the type reference.
     */
    public TypeReference getTypeReference() {
        return typeReference;
    }

    public SourceElement getFirstElement() {
        return (typeReference == null) ? this : typeReference.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (typeReference == null) ? this : typeReference.getFirstElementIncludingBlocks();
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnMetaClassReference(this);
    }

    public ReferencePrefix setReferencePrefix(ReferencePrefix r) {
        return this;
    }


    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        throw new IllegalStateException("Metaclass references are not supported by KeY as"
            + "'java.lang.Class' is not part of the Java Card standard");
    }

}
