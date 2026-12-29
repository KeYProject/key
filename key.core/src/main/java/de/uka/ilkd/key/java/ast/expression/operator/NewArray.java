/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.ArrayInitializer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * The array allocation operator. There are two variants for NewArray:
 * <OL>
 * <LI>Ordinary array construction <BR>
 * <tt>new XYZ[d<sub>1</sub>]...[d<sub>n</sub>]</tt>
 * <LI>Initialized array construction <BR>
 * <tt>new XYZ[]...[] { a<sub>1</sub>, ..., a<sub>n</sub> }</tt>
 * </OL>
 * Contrary to an ordinary New, a NewArray is no ConstructorReference (since all ArrayType
 * constructors are predefined) and is not used as a Statement (since there are no side-effects in
 * the constructor). No access path is required for new, since there is no inner class problem.
 * <p>
 * NewArray has either a list of dimension length expressions, or a single ArrayInitializer.
 */

public class NewArray extends TypeOperator implements Reference, ReferencePrefix {

    /**
     * Dimensions.
     */

    protected final int dimensions;


    /**
     * Array initializer.
     */

    protected final ArrayInitializer arrayInitializer;

    /**
     * the key java type of this array
     */
    private final KeYJavaType keyJavaType;


    /**
     * New array.
     *
     * @param children
     *        an ExtList with the children of this node (remove the ArrayInitializer out of
     *        the list).
     * @param init
     *        the arrayInitializer
     * @param dimensions
     *        an int value.
     */

    public NewArray(ExtList children, KeYJavaType keyJavaType, ArrayInitializer init,
            int dimensions) {
        super(children);
        this.arrayInitializer = init;
        this.dimensions = dimensions;
        this.keyJavaType = keyJavaType;
        assert dimensions > 0;
    }


    /**
     * New array.
     *
     * @param arguments
     *        an array of expressions describing the dimensions
     * @param typeRef
     *        a reference to the arraytype
     * @param init
     *        the arrayInitializer
     * @param dimensions
     *        an int value.
     */
    public NewArray(
            Expression[] arguments, TypeReference typeRef, KeYJavaType keyJavaType,
            ArrayInitializer init, int dimensions) {
        super(arguments, typeRef);
        this.arrayInitializer = init;
        this.dimensions = dimensions;
        this.keyJavaType = keyJavaType;
        assert dimensions > 0;
    }

    public NewArray(PositionInfo pi, List<Comment> c, ImmutableList<Expression> children,
            TypeReference type, KeYJavaType keyJavaType, int dimensions,
            @Nullable ArrayInitializer ai) {
        super(pi, c, children, type);
        this.keyJavaType = keyJavaType;
        this.dimensions = dimensions;
        this.arrayInitializer = ai;
    }

    /**
     * Copies the given array creation expression, replacing its dimension expressions, type, and
     * initializer while preserving position, comments, dimensions, and KeY type.
     *
     * @param source the expression to copy metadata from
     * @param arguments the new dimension expressions
     * @param type the new array type reference
     * @param ai the new array initializer, or null
     */
    public NewArray(NewArray source, ImmutableList<Expression> arguments, TypeReference type,
            @Nullable ArrayInitializer ai) {
        this(source.getPositionInfo(), List.of(source.getComments()), arguments, type,
            source.keyJavaType, source.dimensions, ai);
    }

    public SourceElement getLastElement() {
        return Objects.requireNonNullElse(arrayInitializer, this);
    }

    /**
     * Get arity.
     *
     * @return the int value.
     */

    public int getArity() {
        return 0;
    }

    /**
     * Get precedence.
     *
     * @return the int value.
     */

    public int getPrecedence() {
        return 0;
    }

    /**
     * Get notation.
     *
     * @return the int value.
     */

    public int getNotation() {
        return PREFIX;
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
     * Get array initializer.
     *
     * @return the array initializer.
     */

    public ArrayInitializer getArrayInitializer() {
        return arrayInitializer;
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (typeReference != null) {
            result++;
        }
        if (children != null) {
            result += children.size();
        }
        if (arrayInitializer != null) {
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
        int len;
        if (typeReference != null) {
            if (index == 0) {
                return typeReference;
            }
            index--;
        }
        if (children != null) {
            len = children.size();
            if (len > index) {
                return children.get(index);
            }
            index -= len;
        }
        if (arrayInitializer != null) {
            if (index == 0) {
                return arrayInitializer;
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
        int result = 0;
        if (children != null) {
            result += children.size();
        }
        if (arrayInitializer != null) {
            result++;
        }
        return result;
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
        int len;
        if (children != null) {
            len = children.size();
            if (len > index) {
                return children.get(index);
            }
            index -= len;
        }
        if (arrayInitializer != null) {
            if (index == 0) {
                return arrayInitializer;
            }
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
        v.performActionOnNewArray(this);
    }

    /**
     * We do not have a prefix, so fake it! This way we implement ReferencePrefix
     *
     * @author VK
     */
    public ReferencePrefix getReferencePrefix() {
        return null;
    }

    /**
     * same as getKeYJavaType()
     */
    public KeYJavaType getKeYJavaType(Services javaServ) {
        return getKeYJavaType();
    }

    public KeYJavaType getKeYJavaType() {
        return keyJavaType;
    }

}
