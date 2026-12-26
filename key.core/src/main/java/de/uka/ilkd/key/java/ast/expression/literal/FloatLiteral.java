/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.literal;

import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.ldt.FloatLDT;

import org.key_project.logic.Name;
import org.key_project.util.ExtList;

import org.jspecify.annotations.NonNull;

/**
 * Float literal.
 *
 * @author <TT>AutoDoc</TT>
 */

public non-sealed class FloatLiteral extends Literal {

    /**
     * Textual representation of the value.
     */

    protected final String value;

    /**
     * Returns true if the text of a floating-point literal denotes a float.
     *
     * @param literal
     *        the text of a floating-point literal
     * @return true if the literal has the suffix f or F
     */
    public static boolean isFloatLiteral(String literal) {
        return literal.endsWith("f") || literal.endsWith("F");
    }

    /**
     * Float literal.
     *
     * @param value
     *        a float value.
     */

    public FloatLiteral(float value) {
        super();
        this.value = String.valueOf(value);
    }

    /**
     * Float literal.
     *
     * @param children
     *        an ExtList with all children(here:comments)
     * @param value
     *        a string.
     */

    public FloatLiteral(@NonNull ExtList children, String value) {
        super(children);
        this.value = value;
    }

    /**
     * Float literal.
     *
     * @param value
     *        a string.
     */

    public FloatLiteral(String value) {
        this.value = value;
    }

    /**
     * Float literal with position information and comments.
     *
     * @param pi the position information
     * @param c the comments attached to the literal
     * @param value the textual representation of the value
     */
    public FloatLiteral(PositionInfo pi, List<Comment> c, String value) {
        super(pi, c);
        this.value = value;
    }

    @Override
    public boolean equals(@org.jspecify.annotations.Nullable Object o) {
        if (o == this) {
            return true;
        }
        if (o == null || o.getClass() != this.getClass()) {
            return false;
        }
        return ((FloatLiteral) o).getValue().equals(getValue());
    }

    @Override
    protected int computeHashCode() {
        return 37 * super.computeHashCode() + getValue().hashCode();
    }

    /**
     * Get value.
     *
     * @return the string.
     */

    public String getValue() {
        return value;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(@NonNull Visitor v) {
        v.performActionOnFloatLiteral(this);
    }

    public @NonNull KeYJavaType getKeYJavaType(@NonNull Services javaServ) {
        return javaServ.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_FLOAT);
    }

    @Override
    public @NonNull Name getLDTName() {
        return FloatLDT.NAME;
    }

}
