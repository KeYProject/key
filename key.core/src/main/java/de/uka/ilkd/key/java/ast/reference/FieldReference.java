/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;


import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.jspecify.annotations.NonNull;


public class FieldReference extends VariableReference
        implements MemberReference, ReferenceSuffix, TypeReferenceContainer {

    /**
     * Reference prefix.
     */
    @NonNull
    protected final ReferencePrefix prefix;

    /**
     * Whether this reference was written as an unqualified simple name.
     */
    private final boolean simpleName;

    public FieldReference(@NonNull ProgramVariable pv, ReferencePrefix prefix) {
        super(Objects.requireNonNull(pv));
        this.prefix = constructPrefix(prefix, pv);
        this.simpleName = prefix == null;
    }

    public FieldReference(PositionInfo pi, List<Comment> c, @NonNull ProgramVariable variable,
            ReferencePrefix prefix) {
        this(pi, c, variable, prefix, prefix == null);
    }

    public FieldReference(PositionInfo pi, List<Comment> c, @NonNull ProgramVariable variable,
            ReferencePrefix prefix, boolean simpleName) {
        super(pi, c, variable);
        this.prefix = constructPrefix(prefix, getProgramVariable());
        this.simpleName = simpleName;
    }

    public FieldReference(ProgramVariable pv, ReferencePrefix prefix, PositionInfo pi) {
        this(pv, prefix, pi, prefix == null);
    }

    public FieldReference(ProgramVariable pv, ReferencePrefix prefix, PositionInfo pi,
            boolean simpleName) {
        super(pv, pi);
        this.prefix = constructPrefix(prefix, getProgramVariable());
        this.simpleName = simpleName;
    }

    /**
     * Returns whether this field reference was written as an unqualified simple name, for example
     * {@code I}, rather than qualified by an expression or type, for example {@code this.I} or
     * {@code A.I}.
     *
     * @return true if this reference is an unqualified simple name
     */
    public boolean isSimpleName() {
        return simpleName;
    }

    private ReferencePrefix constructPrefix(ReferencePrefix prefix, ProgramVariable pv) {
        if (prefix == null && !pv.isStatic() && pv.isMember()) {
            return new ThisReference();
        } else {
            return prefix;
        }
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
        if (variable != null) {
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
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds
     */
    public ProgramElement getChildAt(int index) {
        if (prefix != null) {
            if (index == 0) {
                return prefix;
            }
            index--;
        }
        if (variable != null) {
            if (index == 0) {
                return variable;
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
     * Set reference prefix.
     *
     * @author VK
     */
    public ReferencePrefix setReferencePrefix(ReferencePrefix rp) {
        return new FieldReference(variable, rp);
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

    public SourceElement getFirstElement() {
        return (prefix == null) ? variable : prefix.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (prefix == null) ? variable : prefix.getFirstElementIncludingBlocks();
    }


    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnFieldReference(this);
    }

    /**
     * are there "dots" in the prefix?
     */
    public boolean isSingleDeref() {
        return prefix.getReferencePrefix() == null;
    }

}
