/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast;

import java.util.List;

import de.uka.ilkd.key.java.ast.reference.PackageReference;
import de.uka.ilkd.key.java.ast.reference.PackageReferenceContainer;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;

/**
 * Package specification. taken from COMPOST and changed to achieve an immutable structure
 */

public class PackageSpecification extends JavaNonTerminalProgramElement
        implements PackageReferenceContainer {


    /**
     * Reference.
     */

    protected final PackageReference reference;

    /**
     * Package specification.
     *
     * @param children
     *        an ExtList with children
     */

    public PackageSpecification(ExtList children) {
        super(children);
        reference = children.get(PackageReference.class);
    }

    public PackageSpecification(PackageReference packageReference) {
        this.reference = packageReference;
    }

    /**
     * Creates a package specification with explicit metadata.
     *
     * @param pi the position information
     * @param c the comments
     * @param packageReference the package reference
     */
    public PackageSpecification(PositionInfo pi, List<Comment> c,
            PackageReference packageReference) {
        super(pi, c);
        this.reference = packageReference;
    }

    /**
     * Copies the given package specification, replacing its reference while preserving position
     * and comments.
     *
     * @param source the specification to copy metadata from
     * @param packageReference the new reference
     */
    public PackageSpecification(PackageSpecification source, PackageReference packageReference) {
        this(source.getPositionInfo(), List.of(source.getComments()), packageReference);
    }


    public SourceElement getLastElement() {
        return reference;
    }


    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (reference != null) {
            result++;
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
        if (reference != null) {
            if (index == 0) {
                return reference;
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get package reference.
     *
     * @return the package reference.
     */

    public PackageReference getPackageReference() {
        return reference;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnPackageSpecification(this);
    }
}
