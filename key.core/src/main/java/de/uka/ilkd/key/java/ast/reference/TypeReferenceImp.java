/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;

import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.annotation.Annotation;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.rule.MatchConditions;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

/**
 * TypeReferences reference Types by name. A TypeReference can refer to
 * an outer or inner type and hence can also be a {@link MemberReference}, but does not have to. A
 * TypeReference can also occur as part of a reference path and as a prefix for types, too. As a
 * possible suffix for types, it can have other TypeReferences as a prefix, playing the role of a
 * {@link TypeReferenceContainer}.
 */

public abstract class TypeReferenceImp extends JavaNonTerminalProgramElement
        implements TypeReference {


    /**
     * Prefix.
     */
    protected final ReferencePrefix prefix;

    /**
     * Dimensions.
     */
    protected final int dimensions;

    /**
     * Name.
     */
    protected final ProgramElementName name;

    /**
     * Java Annotations (like @NonNull or @Rep).
     */
    protected final ImmutableList<Annotation> annotations;


    /**
     * Constructor for the transformation of RECODER ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: a
     *        ReferencePrefix (as prefix of the type reference) a ProgramElementName (as name for
     *        the type reference) Comments
     * @param dim
     *        the dimension of this type
     */
    protected TypeReferenceImp(ExtList children, int dim) {
        super(children);
        prefix = children.get(ReferencePrefix.class);
        name = children.get(ProgramElementName.class);
        annotations = ImmutableList.of(children.collect(Annotation.class));
        dimensions = dim;
    }


    protected TypeReferenceImp(ProgramElementName name) {
        this(name, ImmutableList.of(), 0, null);
    }

    protected TypeReferenceImp(
            ProgramElementName name,
            ImmutableList<Annotation> annotations,
            int dimension,
            ReferencePrefix prefix) {
        this.name = name;
        this.annotations = annotations;
        this.dimensions = dimension;
        this.prefix = prefix;
    }

    protected TypeReferenceImp(PositionInfo pi, List<Comment> comments,
            ProgramElementName name,
            ImmutableList<Annotation> annotations,
            int dimension,
            ReferencePrefix prefix) {
        super(pi, comments);
        this.name = name;
        this.annotations = annotations;
        this.dimensions = dimension;
        this.prefix = prefix;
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

    @Override
    public ImmutableList<Annotation> getAnnotations() {
        return annotations;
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
        if (prefix instanceof TypeReference && index == 0) {
            return (TypeReference) prefix;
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
     * Get dimensions.
     *
     * @return the int value.
     */
    public int getDimensions() {
        return dimensions;
    }

    /**
     * Get name.
     *
     * @return the string.
     */
    public final String getName() {
        return (name == null) ? null : name.toString();
    }

    public abstract KeYJavaType getKeYJavaType();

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
        v.performActionOnTypeReference(this);
    }


    public MatchConditions match(SourceData source, MatchConditions matchCond) {
        final ProgramElement pe = source.getSource();
        if (!(pe instanceof TypeReference)
                || ((TypeReference) pe).getDimensions() != getDimensions()) {
            return null;
        }

        return super.match(source, matchCond);
    }
}
