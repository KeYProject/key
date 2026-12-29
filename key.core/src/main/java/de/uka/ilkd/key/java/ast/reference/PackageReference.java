/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.JavaNonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.ProgramElementName;

import org.key_project.util.ExtList;

/**
 * Package reference.
 *
 * @author <TT>AutoDoc</TT>
 */
public class PackageReference extends JavaNonTerminalProgramElement
        implements TypeReferenceInfix, PackageReferenceContainer {

    /**
     * Prefix.
     */
    protected final ReferencePrefix prefix;

    /**
     * Name.
     */
    protected final ProgramElementName name;


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: a
     *        ProgramElementName (as the name of the method reference), a ReferencePrefix (as
     *        accessPath to the package), Comments.
     */
    public PackageReference(ExtList children) {
        prefix = children.get(PackageReference.class);
        name = children.get(ProgramElementName.class);
        assert name != null;
    }

    public PackageReference(ProgramElementName name, ReferencePrefix prefix) {
        this.prefix = prefix;
        this.name = name;
        assert name != null;
    }

    /**
     * Creates a package reference with explicit metadata.
     *
     * @param pi the position information
     * @param c the comments
     * @param name the package name
     * @param prefix the package prefix, or null
     */
    public PackageReference(PositionInfo pi, List<Comment> c, ProgramElementName name,
            ReferencePrefix prefix) {
        super(pi, c);
        this.prefix = prefix;
        this.name = name;
        assert name != null;
    }

    /**
     * Copies the given package reference, replacing its name and prefix while preserving position
     * and comments.
     *
     * @param source the reference to copy metadata from
     * @param name the new name
     * @param prefix the new prefix
     */
    public PackageReference(PackageReference source, ProgramElementName name,
            ReferencePrefix prefix) {
        this(source.getPositionInfo(), List.of(source.getComments()), name, prefix);
    }

    public SourceElement getFirstElement() {
        return (prefix == null) ? name : prefix.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (prefix == null) ? name : prefix.getFirstElementIncludingBlocks();
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    public int getChildCount() {
        int result = 0;
        if (prefix != null) {
            result++;
        }
        if (name != null) {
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
        if (prefix != null) {
            if (index == 0) {
                return prefix;
            }
            index--;
        }
        if (name != null) {
            if (index == 0) {
                return name;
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
     * Get the package reference.
     *
     * @return the package reference.
     */
    public PackageReference getPackageReference() {
        return (prefix instanceof PackageReference) ? (PackageReference) prefix : null;
    }


    /**
     * Get name.
     *
     * @return the string.
     */
    public final String getName() {
        return (name == null) ? null : name.toString();
    }

    /**
     * Get identifier.
     *
     * @return the identifier.
     */
    public ProgramElementName getProgramElementName() {
        return name;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnPackageReference(this);
    }

    public ReferencePrefix setReferencePrefix(ReferencePrefix r) {
        return this;
    }

    public boolean equals(Object o) {
        if (o == this) {
            return true;
        }
        if (!(o instanceof PackageReference pr)) {
            return false;
        }
        return pr.name.equals(name) && (pr.prefix == null && prefix == null
                || pr.prefix != null && prefix != null && pr.prefix.equals(prefix));
    }


    public String toString() {
        return (prefix != null ? prefix + "." : "") + getName();
    }
}
