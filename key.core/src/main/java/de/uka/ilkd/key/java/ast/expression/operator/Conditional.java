/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.Operator;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/** The most weird ternary C operator ?: */

@NullMarked
public class Conditional extends Operator {


    /**
     * Conditional.
     *
     * @param children
     *        list of children the first one is the guard expression, the second one the
     *        then expression and the last one the else expr.
     */

    public Conditional(ExtList children) {
        super(children);
    }

    public Conditional(
            @Nullable PositionInfo pi, @Nullable List<Comment> c, Expression accept,
            Expression accept1, Expression accept2) {
        super(pi, c, ImmutableList.of(accept, accept1, accept2));
    }


    /**
     * Get arity.
     *
     * @return the int value.
     */

    public int getArity() {
        return 3;
    }

    /**
     * Get precedence.
     *
     * @return the int value.
     */

    public int getPrecedence() {
        return 12;
    }

    /**
     * Get notation.
     *
     * @return the int value.
     */

    public int getNotation() {
        return INFIX;
    }

    /**
     * Checks if this operator is left or right associative. Conditionals are right associative.
     *
     * @return <CODE>true</CODE>, if the operator is left associative, <CODE>false</CODE> otherwise.
     */

    public boolean isLeftAssociative() {
        return false;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnConditional(this);
    }

    public KeYJavaType getKeYJavaType(Services javaServ, @Nullable ExecutionContext ec) {
        final TypeConverter tc = javaServ.getTypeConverter();
        final KeYJavaType type1 = tc.getKeYJavaType(getExpressionAt(1), ec);
        final KeYJavaType type2 = tc.getKeYJavaType(getExpressionAt(2), ec);
        if (tc.isIdentical(type1, type2)) {
            return type1;
        }

        // numeric types
        if (tc.isNumericalType(type1) && tc.isNumericalType(type2)) {
            if (type1.getJavaType() == PrimitiveType.JAVA_BYTE
                    && type2.getJavaType() == PrimitiveType.JAVA_SHORT
                    || type1.getJavaType() == PrimitiveType.JAVA_SHORT
                            && type2.getJavaType() == PrimitiveType.JAVA_BYTE) {
                return Objects.requireNonNull(
                    javaServ.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_SHORT),
                    "KeYJavaType of short");
            }
            final PrimitiveType javaType2 =
                (PrimitiveType) Objects.requireNonNull(type2.getJavaType(),
                    "java type of the then-branch");
            final PrimitiveType javaType1 =
                (PrimitiveType) Objects.requireNonNull(type1.getJavaType(),
                    "java type of the else-branch");
            // JLS 15.25: only a constant of type int takes the type byte, short or char of the
            // other operand. Assignment contexts also allow constants of other types.
            if (type1.getJavaType() == PrimitiveType.JAVA_INT && tc
                    .isImplicitNarrowing(getExpressionAt(1), (PrimitiveType) type2.getJavaType())) {
                return type2;
            }
            if (type2.getJavaType() == PrimitiveType.JAVA_INT && tc
                    .isImplicitNarrowing(getExpressionAt(2), (PrimitiveType) type1.getJavaType())) {
                return type1;
            }
            return tc.getPromotedType(type1, type2);
        }


        // reference types
        if (tc.isNullType(type1) && tc.isReferenceType(type2)) {
            return type2;
        }
        if (tc.isNullType(type2) && tc.isReferenceType(type1)) {
            return type1;
        }
        if (tc.isAssignableTo(type1, type2)) {
            return type2;
        }
        if (tc.isAssignableTo(type2, type1)) {
            return type1;
        }

        throw new RuntimeException("Could not determine type of conditional " + "expression\n"
            + this + ". This usually means that " + "the Java program is not compilable.");
    }

}
