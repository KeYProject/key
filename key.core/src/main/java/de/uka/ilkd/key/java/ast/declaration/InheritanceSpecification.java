/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.declaration;

import de.uka.ilkd.key.java.ast.JavaNonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.ast.reference.TypeReferenceContainer;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Inheritance specification.
 *
 * @author <TT>AutoDoc</TT>
 */

@NullMarked
public abstract class InheritanceSpecification extends JavaNonTerminalProgramElement
        implements TypeReferenceContainer {

    /**
     * Supertypes.
     */

    protected final @Nullable ImmutableListArray<TypeReference> supertypes;


    /**
     * Inheritance specification.
     */

    protected InheritanceSpecification() {
        this.supertypes = null;
    }

    /**
     * Inheritance specification.
     *
     * @param supertype
     *        a type reference.
     */

    protected InheritanceSpecification(TypeReference supertype) {
        this.supertypes = ImmutableList.asArray(supertype);
    }

    /**
     * Inheritance specification.
     *
     * @param supertypes
     *        a type reference mutable list.
     */

    protected InheritanceSpecification(TypeReference[] supertypes) {
        this.supertypes = ImmutableList.asArray(supertypes);
    }

    /**
     * Inheritance specification.
     *
     * @param children
     *        the ExtList may include: a Comment several TypeReference (as references to
     *        the supertypes) a Comment
     */
    protected InheritanceSpecification(ExtList children) {
        super(children);
        this.supertypes =
            ImmutableList.asArray(children.collect(TypeReference.class));
    }

    public InheritanceSpecification(ImmutableList<TypeReference> types) {
        this.supertypes = ImmutableList.asArray(types);
    }


    public SourceElement getLastElement() {
        if (supertypes == null) {
            return this;
        }
        return supertypes.get(supertypes.size() - 1);
    }


    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (supertypes != null) {
            result += supertypes.size();
        }
        return result;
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
        if (supertypes != null) {
            return supertypes.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get supertypes.
     *
     * @return the type reference array wrapper.
     */

    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public ImmutableList<TypeReference> getSupertypes() {
        return supertypes;
    }

    /**
     * Get the number of type references in this container.
     *
     * @return the number of type references.
     */

    public int getTypeReferenceCount() {
        return (supertypes != null) ? supertypes.size() : 0;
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
        if (supertypes != null) {
            return supertypes.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }
}
