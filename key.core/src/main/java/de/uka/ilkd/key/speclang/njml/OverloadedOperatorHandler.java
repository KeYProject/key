/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.*;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.ldt.LocSetLDT;
import de.uka.ilkd.key.ldt.SeqLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.speclang.translation.SLExpression;
import de.uka.ilkd.key.speclang.translation.SLTranslationException;

import org.key_project.logic.sort.Sort;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This class is used to resolve arithmetic operations to {@link SLExpression}s. These are overladed
 * for different primitive types.
 * <p>
 * It delegates to the {@link JMLOperatorHandler}s registered in the class.
 * <p>
 * Numeric promotion plays into it, too.
 *
 * @author Alexander Weigl
 * @version 1 (1/9/22)
 */
@NullMarked
public class OverloadedOperatorHandler {

    /**
     * Enumeration of all arithmetic operators which can be overloaded.
     */
    public enum JMLOperator {
        /* binaries */
        ADD("+"), SUBTRACT("-"), MULT("*"), DIVISION("/"), MODULO("%"), BITWISE_AND("&"),
        BITWISE_OR("|"), BITWISE_XOR("^"), SHIFT_RIGHT(">>"), SHIFT_LEFT("<<"),
        UNSIGNED_SHIFT_RIGHT(">>>"),
        /* unaries */
        BITWISE_NEGATE("???"), UNARY_MINUS("-"),
        /* predicates */
        LT("<"), GT(">"), GTE(">="), LTE("<=");

        private final String image;

        JMLOperator(String image) {
            this.image = image;
        }

        public static JMLOperator get(String image) {
            for (JMLOperator value : values()) {
                if (value.image.equals(image)) {
                    return value;
                }
            }
            throw new NoSuchElementException("There is no JML operator for " + image);
        }

        public String getImage() {
            return image;
        }
    }

    /**
     * The collection of those operators which take one (not two) arguments.
     */
    public static final Set<JMLOperator> UNARY_OPERATORS =
        EnumSet.of(JMLOperator.BITWISE_NEGATE, JMLOperator.UNARY_MINUS);

    /**
     * The collection of those operators whose result is expected to be boolean.
     */
    public static final Set<JMLOperator> PREDICATES =
        EnumSet.of(JMLOperator.LT, JMLOperator.LTE, JMLOperator.GT, JMLOperator.GTE);

    /**
     * Functional interface that defines how JML arithmetic operators are overloaded for particular
     * arguments.
     */
    public interface JMLOperatorHandler {
        /**
         * Apply the provided arguments to the operator which corresponds to the given JML operator.
         *
         * @param op the JML operator
         * @param left left side of the binary expression
         * @param right right side of the binary expression, null if op is unary.
         * @return null if this handler is not able to do the translation.
         * @throws SLTranslationException if translation fails (incompatible types e.g.)
         */
        @Nullable
        SLExpression build(JMLOperator op, SLExpression left, @Nullable SLExpression right)
                throws SLTranslationException;
    }

    private final List<JMLOperatorHandler> handlers = new ArrayList<>();
    private final IntegerHandler integerHandler;

    public OverloadedOperatorHandler(Services services, SpecMathMode specMathMode) {
        this.integerHandler = new IntegerHandler(services, specMathMode);

        handlers.add(new BinaryBooleanHandler(services));
        handlers.add(new SequenceHandler(services));
        handlers.add(new LocSetHandler(services));
        handlers.add(this.integerHandler);
        handlers.add(new FloatHandler(services));
        handlers.add(new DoubleHandler(services));
        // handlers.add(new RealHandler(services));
    }

    /**
     * Sets the spec math mode and returns the previous mode
     *
     * @param specMathMode new spec math mode
     * @return old spec math mode
     */
    public SpecMathMode replaceSpecMathMode(SpecMathMode specMathMode) {
        return integerHandler.replaceSpecMathMode(specMathMode);
    }

    /**
     * @return the spec math mode
     */
    public SpecMathMode getSpecMathMode() {
        return integerHandler.getSpecMathMode();
    }

    public @Nullable SLExpression build(JMLOperator op, SLExpression left,
            @Nullable SLExpression right)
            throws SLTranslationException {
        for (JMLOperatorHandler handler : handlers) {
            var term = handler.build(op, left, right);
            if (term != null) {
                return term;
            }
        }
        return null;
    }

    /**
     * When {@link #build} could not resolve an operator, this produces a hint for the error message
     * in case the operator is actually available in a different spec math mode. For instance {@code
     * >>>} is defined for {@code int}/{@code long} but not for {@code \bigint}, so in the default
     * bigint mode it fails no matter how the operands are cast - the useful advice is to change the
     * spec math mode, not the operand types.
     *
     * @param op the operator that {@link #build} could not resolve
     * @return a one-sentence hint, or the empty string when there is nothing useful to add
     */
    public String modeHint(JMLOperator op) {
        SpecMathMode current = integerHandler.getSpecMathMode();
        EnumSet<SpecMathMode> supporting = integerHandler.supportingModes(op);
        supporting.remove(current);
        if (supporting.isEmpty()) {
            return "";
        }
        List<String> modifiers = new ArrayList<>();
        for (SpecMathMode mode : supporting) {
            modifiers.add(specMathModifier(mode));
        }
        return String.format(
            "The '%s' operator is not available in the '%s' spec math mode; "
                + "it is available under %s (set as a class or method modifier).",
            op.getImage(), specMathModifier(current), String.join(" or ", modifiers));
    }

    private static String specMathModifier(SpecMathMode mode) {
        return switch (mode) {
            case JAVA -> "spec_java_math";
            case SAFE -> "spec_safe_math";
            case BIGINT -> "spec_bigint_math";
        };
    }


    public static class SequenceHandler implements JMLOperatorHandler {
        private final SeqLDT ldtSequence;
        private final TermBuilder tb;

        public SequenceHandler(Services services) {
            ldtSequence = services.getTypeConverter().getSeqLDT();
            tb = services.getTermBuilder();
        }

        @Override
        public @Nullable SLExpression build(JMLOperator op, SLExpression left,
                @Nullable SLExpression right)
                throws SLTranslationException {
            if (right == null) {
                return null;
            }
            JTerm leftTerm = Objects.requireNonNull(left.getTerm(), "sequence operand is no term");
            JTerm rightTerm =
                Objects.requireNonNull(right.getTerm(), "sequence operand is no term");
            if (leftTerm.sort() == ldtSequence.targetSort()
                    && rightTerm.sort() == ldtSequence.targetSort()) {
                if (op == JMLOperator.ADD) {
                    return new SLExpression(tb.seqConcat(left.getTerm(), right.getTerm()));
                }
            }
            return null;
        }
    }

    public static class LocSetHandler implements JMLOperatorHandler {
        private final LocSetLDT ldt;
        private final TermBuilder tb;

        public LocSetHandler(Services services) {
            ldt = services.getTypeConverter().getLocSetLDT();
            tb = services.getTermBuilder();
        }

        @Override
        public @Nullable SLExpression build(JMLOperator op, SLExpression left,
                @Nullable SLExpression right)
                throws SLTranslationException {
            if (right == null) {
                return null;
            }
            final var l = Objects.requireNonNull(left.getTerm(), "locset operand is no term");
            final var r = Objects.requireNonNull(right.getTerm(), "locset operand is no term");
            if (l.sort() == ldt.targetSort() && r.sort() == ldt.targetSort()) {
                return switch (op) {
                    case ADD, BITWISE_OR -> new SLExpression(tb.union(l, r));
                    case SUBTRACT -> new SLExpression(tb.setMinus(l, r));
                    case MULT, BITWISE_AND -> new SLExpression(tb.intersect(l, r));
                    case LT -> new SLExpression(tb.and(tb.subset(l, r), tb.not(tb.equals(l, r))));
                    case LTE -> new SLExpression(tb.subset(l, r));
                    case GT -> new SLExpression(tb.and(tb.subset(r, l), tb.not(tb.equals(l, r))));
                    case GTE -> new SLExpression(tb.subset(r, l));
                    default -> null;
                };
            }
            return null;
        }
    }

    private static class BinaryBooleanHandler implements JMLOperatorHandler {
        private final Sort sortBoolean;
        private final TermBuilder tb;

        public BinaryBooleanHandler(Services services) {
            sortBoolean = services.getTypeConverter().getBooleanLDT().targetSort();
            tb = services.getTermBuilder();
        }

        @Override
        public @Nullable SLExpression build(JMLOperator op, SLExpression left,
                @Nullable SLExpression right) {
            final JTerm leftTerm =
                Objects.requireNonNull(left.getTerm(), "boolean operand is no term");
            if ((leftTerm.sort() == sortBoolean || leftTerm.sort() == JavaDLTheory.FORMULA)
                    && (rightTerm(right).sort() == sortBoolean
                            || rightTerm(right).sort() == JavaDLTheory.FORMULA)) {
                final var t1 = tb.convertToFormula(leftTerm);
                final var t2 = tb.convertToFormula(rightTerm(right));
                return switch (op) {
                    case BITWISE_AND -> new SLExpression(tb.and(t1, t2));
                    case BITWISE_OR -> new SLExpression(tb.or(t1, t2));
                    case BITWISE_XOR -> new SLExpression(
                        tb.or(tb.and(t1, tb.not(t2)), tb.and(tb.not(t1), t2)));
                    default -> null;
                };
            }
            return null;
        }

        /**
         * The term of the right operand; a missing operand (which the previous code
         * dereferenced unconditionally) fails with an NPE here as before.
         */
        private static JTerm rightTerm(@Nullable SLExpression right) {
            return Objects.requireNonNull(
                Objects.requireNonNull(right, "binary boolean operator needs a right operand")
                        .getTerm(),
                "boolean operand is no term");
        }
    }
}
