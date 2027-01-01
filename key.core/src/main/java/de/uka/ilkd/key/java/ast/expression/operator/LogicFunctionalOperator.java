/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.ProgramElementWithKind;
import de.uka.ilkd.key.java.ast.SourceData;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.Operator;
import de.uka.ilkd.key.java.ast.expression.operator.LogicFunctionalOperator.LogicFunction;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.pp.PrettyPrinter;
import de.uka.ilkd.key.rule.MatchConditions;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.pp.PrettyPrinter.*;

/**
 *
 * @author Alexander Weigl
 * @version 1 (4/12/26)
 */
public class LogicFunctionalOperator extends Operator
        implements ProgramElementWithKind<LogicFunction> {

    public LogicFunctionalOperator(PositionInfo pi, List<Comment> comments, LogicFunction function,
            Expression... args) {
        super(pi, comments, ImmutableList.ofFixedSize(args));
        this.function = Objects.requireNonNull(function);
    }

    public LogicFunctionalOperator(LogicFunction function, Expression... args) {
        super(args);
        this.function = Objects.requireNonNull(function);
    }

    public LogicFunctionalOperator(PositionInfo pi, List<Comment> c, LogicFunction fn,
            ImmutableList<Expression> args) {
        super(pi, c, args);
        this.function = Objects.requireNonNull(fn);
    }

    public LogicFunctionalOperator(LogicFunction function, ExtList changeList) {
        super(changeList);
        this.function = Objects.requireNonNull(function);
    }


    public enum LogicFunction {
        Intersect(2, PrimitiveType.JAVA_LOCSET, AsFunction("\\intersect"), "\\intersect"),
        SetUnion(2, PrimitiveType.JAVA_LOCSET, AsFunction("\\set_union"), "\\set_union"),
        SetMinus(2, PrimitiveType.JAVA_LOCSET, AsFunction("\\set_minus"), "\\set_minus"),
        AllObjects(1, PrimitiveType.JAVA_LOCSET, AsFunction("\\all_objects"), "\\all_objects"),
        SeqPut(3, PrimitiveType.JAVA_SEQ, AsFunction("\\seq_upd"), "\\seq_upd"),
        SeqGet(1, PrimitiveType.JAVA_INT, AsArrayAccess(), "\\seq_get"),
        SeqReverse(1, PrimitiveType.JAVA_SEQ, AsFunction("\\seq_reverse"), "\\seq_reverse"),
        AllFields(1, PrimitiveType.JAVA_LOCSET, AsFunction("\\all_fields"), "\\all_fields"),
        SeqIndexOf(2, PrimitiveType.JAVA_INT, AsFunction("\\indexOf"), "\\indexOf"),
        SeqSingleton(1, PrimitiveType.JAVA_SEQ, AsFunction("\\seq_singleton"),
                "\\seq_singleton"),
        SeqSub(3, PrimitiveType.JAVA_SEQ, AsFunction("\\seq_sub"), "\\seq_sub"),
        SeqConcat(2, PrimitiveType.JAVA_SEQ, AsFunction("\\seq_concat"), "\\seq_concat"),
        Singleton(1, PrimitiveType.JAVA_LOCSET, AsFunction("\\singleton"), "\\singleton"),
        SeqLength(1, PrimitiveType.JAVA_INT, AsSuffix("length"), "\\seq_length");

        public final int arity;
        public final int precedence;
        public final PrimitiveType returnType;
        public final PrettyPrinter.PrintOp format;

        /** The JML function symbol this operator represents. */
        public final String jmlName;

        LogicFunction(int arity, PrimitiveType returnType, PrettyPrinter.PrintOp format,
                String jmlName) {
            this.arity = arity;
            this.precedence = 1;
            this.returnType = returnType;
            this.format = format;
            this.jmlName = jmlName;
        }

        /**
         * Returns the logic function represented by the given JML function call name, or
         * {@code null} if the call is not a built-in JML logic function.
         *
         * @param name the JML function name (including the leading backslash)
         * @return the matching function or {@code null}
         */
        public static @Nullable LogicFunction fromJmlName(String name) {
            for (LogicFunction function : values()) {
                if (function.jmlName.equals(name)) {
                    return function;
                }
            }
            return null;
        }
    }

    private final LogicFunction function;

    public LogicFunction getFunction() {
        return function;
    }

    @Override
    public LogicFunction getKind() {
        return function;
    }

    @Override
    public int getArity() {
        return function.arity;
    }

    @Override
    public int getPrecedence() {
        return function.precedence;
    }

    @Override
    public int getNotation() {
        return PREFIX;
    }

    @Override
    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        return javaServ.getJavaInfo().getPrimitiveKeYJavaType(function.returnType);
    }

    @Override
    public @Nullable MatchConditions match(SourceData source, MatchConditions matchCond) {
        final ProgramElement src = source.getSource();
        if (src instanceof LogicFunctionalOperator other) {
            if (getFunction().equals(other.getFunction())) {
                return super.match(source, matchCond);
            }
        }
        return null;
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnLogicFunctionalOperator(this);
    }

    @Override
    public boolean equals(Object o) {
        if (!(o instanceof LogicFunctionalOperator that))
            return false;
        if (!super.equals(o))
            return false;
        return function == that.function;
    }

    @Override
    protected int computeHashCode() {
        return 0x01000193 * super.computeHashCode() + function.hashCode();
    }
}
