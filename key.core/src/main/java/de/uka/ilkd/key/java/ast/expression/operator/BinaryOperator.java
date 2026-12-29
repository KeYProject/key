/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.TypeConverter;
import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.ProgramElementWithKind;
import de.uka.ilkd.key.java.ast.SourceData;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.Operator;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.rule.MatchConditions;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

public final class BinaryOperator extends Operator
        implements ProgramElementWithKind<BinaryOperatorKind> {
    private final BinaryOperatorKind kind;

    public BinaryOperator(BinaryOperatorKind binaryOperatorKind, ExtList operands) {
        super(operands);
        kind = Objects.requireNonNull(binaryOperatorKind);
        assert getChildCount() == 2;
    }

    public BinaryOperator(BinaryOperatorKind kind, Expression lhs, Expression rhs) {
        super(lhs, rhs);
        this.kind = Objects.requireNonNull(kind);
        assert getChildCount() == 2;
    }

    public BinaryOperator(PositionInfo pi, List<Comment> c,
            BinaryOperatorKind kind, Expression lhs, Expression rhs) {
        super(pi, c,
            ImmutableList.of(Objects.requireNonNull(lhs), Objects.requireNonNull(rhs)));
        this.kind = Objects.requireNonNull(kind);
        assert getChildCount() == 2;
    }

    /**
     * Copies the given binary operator, replacing its kind and operands while preserving position
     * and comments.
     *
     * @param source the operator to copy metadata from
     * @param binaryOperatorKind the new operator kind
     * @param lhs the new left operand
     * @param rhs the new right operand
     */
    public BinaryOperator(BinaryOperator source, BinaryOperatorKind binaryOperatorKind,
            Expression lhs, Expression rhs) {
        this(source.getPositionInfo(), List.of(source.getComments()), binaryOperatorKind, lhs,
            rhs);
    }


    public BinaryOperatorKind getKind() {
        return kind;
    }

    public int getArity() {
        return 2;
    }

    @Override
    public int getPrecedence() {
        return kind.precedence;
    }

    @Override
    public int getNotation() {
        return INFIX;
    }

    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        final TypeConverter tc = javaServ.getTypeConverter();
        if (kind.isBoolean()) {
            return javaServ.getTypeConverter().getBooleanType();
        }

        try {
            return tc.getPromotedType(tc.getKeYJavaType((Expression) getChildAt(0), ec),
                tc.getKeYJavaType((Expression) getChildAt(1), ec));
        } catch (Exception e) {
            throw new RuntimeException("Type promotion failed (see below). Operator was " + this,
                e);
        }
    }

    @Override
    public MatchConditions match(SourceData source, MatchConditions matchCond) {
        final ProgramElement src = source.getSource();
        if (src instanceof BinaryOperator other) {
            if (this.kind.equals(other.getKind())) {
                return super.match(source, matchCond);
            }
        }
        return null;
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnBinaryOperator(this);
    }

    @Override
    public boolean equals(Object o) {
        if (!(o instanceof BinaryOperator b))
            return false;
        if (!super.equals(o))
            return false;
        return kind == b.kind;
    }

    @Override
    protected int computeHashCode() {
        return 0x01000193 * super.computeHashCode() + kind.hashCode();
    }
}
