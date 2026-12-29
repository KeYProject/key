/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

/**
 * Instanceof.
 *
 * @author <TT>AutoDoc</TT>
 */

public class Instanceof extends TypeOperator {


    /**
     * Instanceof.
     *
     * @param children
     *        an ExtList with all children of this node the first children in list will be
     *        the expression on the left side, the second the one on the right side a type
     *        reference.
     */

    public Instanceof(ExtList children) {
        super(children);
        assert this.getChildCount() == 2 : "not 2 children but " + this.getChildCount();
    }


    public Instanceof(Expression unaryChild, TypeReference typeref) {
        super(unaryChild, typeref);
        assert this.getChildCount() == 2 : "not 2 children but " + this.getChildCount();
    }

    public Instanceof(PositionInfo pi, List<Comment> c, Expression lhs, TypeReference type) {
        super(pi, c, ImmutableList.ofFixedSize(lhs), type);
    }

    /**
     * Copies the given instanceof expression, replacing its operand and type while preserving
     * position and comments.
     *
     * @param source the expression to copy metadata from
     * @param lhs the new operand
     * @param type the new type reference
     */
    public Instanceof(Instanceof source, Expression lhs, TypeReference type) {
        this(source.getPositionInfo(), List.of(source.getComments()), lhs, type);
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (children != null) {
            result += children.size();
        }
        if (typeReference != null) {
            result++;
        }
        return result;
    }

    public SourceElement getLastElement() {
        return typeReference;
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
        int len;
        if (children != null) {
            len = children.size();
            if (len > index) {
                return children.get(index);
            }
            index -= len;
        }
        if (typeReference != null) {
            if (index == 0) {
                return typeReference;
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get arity.
     *
     * @return the int value.
     */

    public int getArity() {
        return 1;
    }

    /**
     * Get precedence.
     *
     * @return the int value.
     */

    public int getPrecedence() {
        return 5;
    }

    /**
     * Get notation.
     *
     * @return the int value.
     */

    public int getNotation() {
        return POSTFIX;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnInstanceof(this);
    }

    public KeYJavaType getKeYJavaType(Services javaServ) {
        return javaServ.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_BOOLEAN);
    }

    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        return getKeYJavaType(javaServ);
    }

}
