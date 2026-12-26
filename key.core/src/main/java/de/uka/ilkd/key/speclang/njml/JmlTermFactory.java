/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.*;
import java.util.function.BiFunction;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.TypeConverter;
import de.uka.ilkd.key.java.ast.Label;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.ldt.*;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ArraySort;
import de.uka.ilkd.key.parser.ParserException;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.proof.OpReplacer;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.speclang.jml.JMLSpecExtractor;
import de.uka.ilkd.key.speclang.njml.OverloadedOperatorHandler.JMLOperator;
import de.uka.ilkd.key.speclang.translation.SLExceptionFactory;
import de.uka.ilkd.key.speclang.translation.SLExpression;
import de.uka.ilkd.key.speclang.translation.SLTranslationException;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.Name;
import org.key_project.logic.Named;
import org.key_project.logic.Namespace;
import org.key_project.logic.TermCreationException;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.Pair;

import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static java.text.MessageFormat.format;

/**
 * Old legacy factory methods for constructing KeY terms for JML constructs.
 */
@NullMarked
public final class JmlTermFactory {
    public static final Logger LOGGER = LoggerFactory.getLogger(JmlTermFactory.class);

    public Services services;
    public final TermBuilder tb;
    public final SLExceptionFactory exc;
    // public final JMLArithmeticHelper arithmeticHelper;
    public final List<PositionedString> warnings = new ArrayList<>();
    public static final Map<String, String> jml2jdl;

    static {
        Map<String, String> tmp = new TreeMap<>();
        tmp.put("\\map_get", "mapGet");
        tmp.put("\\map_empty", "mapEmpty");
        tmp.put("\\map_singleton", "mapSingleton");
        tmp.put("\\map_override", "mapOverride");
        tmp.put("\\seq_2_map", "seq2map");
        tmp.put("\\map_update", "mapUpdate");
        tmp.put("\\map_remove", "mapRemove");
        tmp.put("\\in_domain", "inDomain");
        tmp.put("\\domain_implies_created", "inDomainImpliesCreated");
        tmp.put("\\is_finite", "isFinite");
        tmp.put("\\map_size", "mapSize");
        jml2jdl = Collections.unmodifiableMap(tmp);
    }

    private final OverloadedOperatorHandler overloadedFunctionHandler;


    public JmlTermFactory(SLExceptionFactory exc, Services services,
            @Nullable SpecMathMode specMathMode) {

        this.exc = exc;
        this.services = services;
        this.tb = services.getTermBuilder();
        overloadedFunctionHandler = new OverloadedOperatorHandler(services, specMathMode);
    }

    public SpecMathMode replaceSpecMathMode(SpecMathMode specMathMode) {
        return overloadedFunctionHandler.replaceSpecMathMode(specMathMode);
    }

    /**
     * Ensure that <code>term</code> is a boolean term. If it is a formula, convert it to a boolean
     * term.
     */
    public JTerm ensureTerm(JTerm term) {
        if (term.sort() == JavaDLTheory.FORMULA) {
            // bugfix (CS): t.getTerm() delivers a formula instead of a
            // boolean term; obviously the original boolean terms are
            // converted to formulas somewhere else; however, we need
            // boolean terms instead of formulas here
            return tb.convertToBoolean(term);
        }
        return term;
    }

    // region reach
    public SLExpression reach(JTerm t, SLExpression e1, SLExpression e2,
            @Nullable SLExpression e3) {
        final LogicVariable stepsLV = e3 == null
                ? new LogicVariable(new Name("n"),
                    services.getTypeConverter().getIntegerLDT().targetSort())
                : null;
        final JTerm h = tb.getBaseHeap();
        final JTerm s = getFields(t);
        final JTerm o = Objects.requireNonNull(e1.getTerm(), "operand is no term");
        final JTerm o2 = Objects.requireNonNull(e2.getTerm(), "operand is no term");
        final JTerm n = e3 == null ? tb.var(Objects.requireNonNull(stepsLV))
                : Objects.requireNonNull(e3.getTerm(), "operand is no term");
        JTerm reach = tb.reach(h, s, o, o2, n);
        if (e3 == null) {
            reach = tb.ex(Objects.requireNonNull(stepsLV), reach);
        }
        return new SLExpression(reach);
    }

    public SLExpression reachLocs(JTerm t, SLExpression e1, SLExpression e2,
            @Nullable SLExpression e3) {
        final LogicVariable objLV =
            new LogicVariable(new Name("o"), services.getJavaInfo().objectSort());
        final LogicVariable stepsLV = e3 == null
                ? new LogicVariable(new Name("n"),
                    services.getTypeConverter().getIntegerLDT().targetSort())
                : null;
        final JTerm h = tb.getBaseHeap();
        final JTerm s = getFields(t);
        final JTerm o = Objects.requireNonNull(e1.getTerm(), "operand is no term");
        final JTerm o2 = tb.var(objLV);
        final JTerm n = e3 == null ? tb.var(Objects.requireNonNull(stepsLV))
                : Objects.requireNonNull(e3.getTerm(), "operand is no term");
        JTerm reach = tb.reach(h, s, o, o2, n);
        if (e3 == null) {
            reach = tb.ex(Objects.requireNonNull(stepsLV), reach);
        }

        final LogicVariable fieldLV = new LogicVariable(new Name("f"),
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(),
                "heap LDT not registered").getFieldSort());
        final JTerm locSet =
            tb.setComprehension(new LogicVariable[] { objLV, fieldLV }, reach, o2, tb.var(fieldLV));

        return createIntersect(locSet, services.getJavaInfo());
    }


    /**
     * Creates an "all-objects" term from a store-ref term.
     *
     * @param t store-ref term, needs to be a union of singletons
     * @return allObjects term (see <code>LocSetADT</code>) @ in case <code>t</code> is not a
     *         store-ref term cosisting of unions of singletons
     */
    private JTerm getFields(JTerm t) {
        final LocSetLDT locSetLDT = services.getTypeConverter().getLocSetLDT();
        if (t.op().equals(locSetLDT.getUnion())) {
            final JTerm sub0 = getFields(t.sub(0));
            final JTerm sub1 = getFields(t.sub(1));
            return tb.union(sub0, sub1);
        } else if (t.op().equals(locSetLDT.getSingleton())) {
            return tb.allObjects(t.sub(0).sub(1));
        } else {
            throw exc.createException0("Inacceptable field expression: " + t);
        }
    }
    // endregion


    // region quantification
    private JTerm typerestrictMinAndMax(KeYJavaType kjt, final boolean nullable,
            Iterable<LogicVariable> qvs) {
        final Type type = Objects.requireNonNull(kjt.getJavaType(), "no operand java type");
        final int arrayDepth = JMLSpecExtractor.arrayDepth(type, services);
        JTerm res = tb.tt();
        for (var qv : qvs) {
            if (type instanceof PrimitiveType) {
                if (type == PrimitiveType.JAVA_BYTE) {
                    res = tb.and(res, tb.inByte(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_SHORT) {
                    res = tb.and(res, tb.inShort(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_CHAR) {
                    res = tb.and(res, tb.inChar(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_INT) {
                    res = tb.and(res, tb.inInt(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_LONG) {
                    res = tb.and(res, tb.inLong(tb.var(qv)));
                }
            } else {
                // assume reference type
                if (nullable) {
                    res = tb.and(res, tb.created(tb.var(qv)));
                } else {
                    final JTerm nonNull =
                        arrayDepth > 0 ? tb.deepNonNull(tb.var(qv), tb.zTerm(arrayDepth))
                                : tb.not(tb.equals(tb.var(qv), tb.NULL()));
                    res = tb.and(res, tb.and(tb.created(tb.var(qv)), nonNull));
                }
            }
        }
        return res;
    }

    public SLExpression quantifiedMin(JTerm _guard, JTerm body, KeYJavaType declsType,
            boolean nullable, ImmutableList<LogicVariable> qvs) {
        JTerm guard = tb.convertToFormula(_guard);
        assert guard.sort() == JavaDLTheory.FORMULA;
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        if (body.sort() != intSort) {
            throw exc.createException0("body of \\min expression must be integer type");
        }
        final JTerm tr = typerestrictMinAndMax(declsType, nullable, qvs);
        final JTerm min = tb.min(qvs, tb.andSC(tr, guard), body, services);
        final KeYJavaType type =
            services.getTypeConverter().getKeYJavaType(PrimitiveType.JAVA_BIGINT);
        return new SLExpression(min, type);
    }

    public SLExpression quantifiedMax(JTerm _guard, JTerm body, KeYJavaType declsType,
            boolean nullable, ImmutableList<LogicVariable> qvs) {
        JTerm guard = tb.convertToFormula(_guard);
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        if (body.sort() != intSort) {
            throw exc.createException0("body of \\max expression must be integer type");
        }
        final JTerm tr = typerestrictMinAndMax(declsType, nullable, qvs);
        final JTerm max = tb.max(qvs, tb.andSC(tr, guard), body, services);
        final KeYJavaType type =
            services.getTypeConverter().getKeYJavaType(PrimitiveType.JAVA_BIGINT);

        return new SLExpression(max, type);
    }

    public @NonNull SLExpression quantifiedNumOf(@Nullable JTerm t1, JTerm t2,
            KeYJavaType declsType,
            boolean nullable, Iterable<LogicVariable> qvs,
            @Nullable KeYJavaType resultType) {
        BoundedNumericalQuantifier bounded = (qv, lo, hi, body) -> {
            final JTerm cond = tb.ife(tb.convertToFormula(body), tb.one(), tb.zero());
            return tb.bsum(qv, lo, hi, cond);
        };
        UnboundedNumericalQuantifier unbounded = (javaType, n, vars, range, body) -> {
            final JTerm tr = typerestrict(javaType, n, vars);
            final JTerm cond = tb.ife(tb.convertToFormula(body), tb.one(), tb.zero());
            return tb.sum(vars, tb.andSC(tr, range), cond);
        };
        return numeralQuantifier(declsType, nullable, qvs, t1, t2, resultType, unbounded, bounded);
    }

    public @NonNull SLExpression quantifiedProduct(KeYJavaType declsType, boolean nullable,
            Iterable<LogicVariable> qvs, @Nullable JTerm t1, JTerm t2,
            @Nullable KeYJavaType resultType) {
        BoundedNumericalQuantifier bounded =
            (qv, lo, hi, body) -> tb.bprod(qv, lo, hi, body, services);

        UnboundedNumericalQuantifier unbounded = (javaType, n, q, range, body) -> {
            final JTerm tr = typerestrict(javaType, n, q);
            return tb.prod(q, tb.andSC(tr, range), body, services);
        };
        return numeralQuantifier(declsType, nullable, qvs, t1, t2, resultType, unbounded, bounded);
    }

    public @NonNull SLExpression quantifiedSum(KeYJavaType javaType, boolean nullable,
            Iterable<LogicVariable> qvs, @Nullable JTerm t1, JTerm t2,
            @Nullable KeYJavaType resultType) {
        BoundedNumericalQuantifier bounded = tb::bsum;
        UnboundedNumericalQuantifier unbounded = (declsType, n, vars, range, body) -> {
            final JTerm tr = typerestrict(declsType, n, vars);
            return tb.sum(vars, tb.andSC(tr, range), body);
        };
        return numeralQuantifier(javaType, nullable, qvs, t1, t2, resultType, unbounded, bounded);
    }

    public SLExpression forall(JTerm preTerm, JTerm bodyTerm, KeYJavaType declsType,
            ImmutableList<LogicVariable> declVars, boolean nullable,
            @Nullable KeYJavaType resultType) {
        BiFunction<QuantifiableVariable, JTerm, JTerm> quantify = tb::all;
        BiFunction<JTerm, JTerm, JTerm> combineGuard = tb::imp;
        return simpleQuantifier(preTerm, bodyTerm, declsType, declVars, nullable, resultType,
            quantify, combineGuard);
    }

    public SLExpression exists(JTerm preTerm, JTerm bodyTerm, KeYJavaType declsType,
            ImmutableList<LogicVariable> declVars, boolean nullable,
            @Nullable KeYJavaType resultType) {
        boolean isGeneralized = false;
        BiFunction<QuantifiableVariable, JTerm, JTerm> quantify = tb::ex;
        BiFunction<JTerm, JTerm, JTerm> combineGuard = tb::andSC;
        return simpleQuantifier(preTerm, bodyTerm, declsType, declVars, nullable, resultType,
            quantify, combineGuard);
    }

    private SLExpression simpleQuantifier(JTerm preTerm, JTerm bodyTerm, KeYJavaType declsType,
            ImmutableList<LogicVariable> declVars, boolean nullable,
            @Nullable KeYJavaType resultType,
            BiFunction<QuantifiableVariable, JTerm, JTerm> combine,
            BiFunction<JTerm, JTerm, JTerm> combineQuantifiedTerms) {
        final Type type = Objects.requireNonNull(declsType.getJavaType(), "no operand java type");
        final int arrayDepth = JMLSpecExtractor.arrayDepth(type, services);

        if (resultType == null) {
            // quick fix. may happen with \num_of
            resultType = services.getTypeConverter().getKeYJavaType(PrimitiveType.JAVA_BIGINT);
        }

        for (LogicVariable lv : declVars) {
            preTerm = tb.and(preTerm, tb.reachableValue(tb.var(lv), declsType));
            if (lv.sort().extendsTrans(services.getJavaInfo().objectSort()) && !nullable) {
                final JTerm nonNull =
                    arrayDepth > 0 ? tb.deepNonNull(tb.var(lv), tb.zTerm(arrayDepth))
                            : tb.not(tb.equals(tb.var(lv), tb.NULL()));
                preTerm = tb.and(preTerm, nonNull);
            }
        }
        JTerm t1 = preTerm;
        JTerm t2 = tb.convertToFormula(bodyTerm);
        JTerm result = combineQuantifiedTerms.apply(t1, t2);
        for (LogicVariable qv : declVars) {
            result = combine.apply(qv, result);
        }
        return new SLExpression(result);
    }


    /*
     * public SLExpression translateGeneralizedQuantifiers(KeYJavaType declsType, boolean nullable,
     * Iterable<LogicVariable> qvs, Term t1, Term t2, KeYJavaType resultType) {
     * Iterator<LogicVariable> it = qvs.iterator(); LogicVariable qv = it.next(); assert resultType
     * != null; if (it.hasNext()) { throw new
     * SLTranslationException("Only one quantified variable is allowed in this context."); } Term
     * cond = tb.convertToBoolean(tb.and(t1, t2)); return new SLExpression(translateQuantifier(qv,
     * cond), resultType); }
     */

    private boolean isBoundedNumerical(JTerm a, LogicVariable lv) {
        return lowerBound(a, lv) != null && upperBound(a, lv) != null;
    }


    /**
     * Extracts lower bound from <code>a</code> if it matches the pattern.
     *
     * @param a guard to be disected
     * @param lv variable bound by quantifier
     * @return lower bound term (or null)
     */
    private @Nullable JTerm lowerBound(JTerm a, LogicVariable lv) {
        if (a.arity() == 2 && a.op() == Junctor.AND && a.sub(0).arity() == 2
                && a.sub(0).sub(1).op() == lv && a.sub(0).op()
                        .equals(services.getTypeConverter().getIntegerLDT().getLessOrEquals())) {
            return a.sub(0).sub(0);
        }
        return null;
    }

    /**
     * Extracts upper bound from <code>a</code> if it matches the pattern.
     *
     * @param a guard to be disected
     * @param lv variable bound by quantifier
     * @return upper bound term (or null)
     */
    public @Nullable JTerm upperBound(JTerm a, LogicVariable lv) {
        if (a.arity() == 2 && a.op() == Junctor.AND && a.sub(1).arity() == 2
                && a.sub(1).sub(0).op() == lv && a.sub(1).op()
                        .equals(services.getTypeConverter().getIntegerLDT().getLessThan())) {
            return a.sub(1).sub(1);
        }
        return null;
    }

    private @NonNull SLExpression numeralQuantifier(KeYJavaType declsType, boolean nullable,
            Iterable<LogicVariable> qvs, @Nullable JTerm t1, JTerm t2,
            @Nullable KeYJavaType resultType,
            UnboundedNumericalQuantifier unbounded, BoundedNumericalQuantifier bounded) {
        Iterator<LogicVariable> it = qvs.iterator();
        LogicVariable lv = it.next();
        JTerm t;
        if (it.hasNext() || !isBoundedNumerical(Objects.requireNonNull(t1, "no range"), lv)) {
            // not interval range, create unbounded comprehension term
            ImmutableList<LogicVariable> _qvs =
                ImmutableList.<LogicVariable>singleton(lv);
            while (it.hasNext()) {
                _qvs = _qvs.prepend(it.next());
            }
            t = unbounded.apply(declsType, nullable, _qvs,
                Objects.requireNonNull(t1, "no range"), t2);
        } else {
            final JTerm range = Objects.requireNonNull(t1, "no range");
            t = bounded.apply(lv, Objects.requireNonNull(lowerBound(range, lv), "no lower bound"),
                Objects.requireNonNull(upperBound(range, lv), "no upper bound"), t2);
        }

        if (resultType == null) {
            resultType = services.getTypeConverter().getKeYJavaType(t2);
        }

        // cast to specific JML type (fixes bug #1347)
        return buildBigintTruncationExpression(resultType, t);
    }

    public ImmutableList<JTerm> infflowspeclist(ImmutableList<JTerm> result) {
        return result;
    }

    public @Nullable JTerm notModified(@Nullable JTerm term, SLExpression t) {
        return null;
    }

    public @NonNull SLExpression binary(OverloadedOperatorHandler.JMLOperator jmlOperator,
            SLExpression left,
            SLExpression right) {
        try {
            SLExpression result = overloadedFunctionHandler.build(jmlOperator, left, right);
            if (result == null) {
                String message = String.format(
                    "Operator '%s' is not defined for operands of type '%s' and '%s' (in '%s %s %s').",
                    jmlOperator.getImage(), typeName(left), typeName(right),
                    describe(left), jmlOperator.getImage(), describe(right));
                throw exc.createException0(withModeHint(message, jmlOperator));
            }
            return result;
        } catch (SLTranslationException e) {
            throw exc.createException0("Error while converting a binary expression", e);
        }
    }

    /**
     * Appends a spec-math-mode hint to {@code message} when the operator that failed to resolve is
     * actually available in a different mode (e.g. {@code >>>} is unavailable for {@code \bigint}).
     */
    private String withModeHint(String message, JMLOperator op) {
        String hint = overloadedFunctionHandler.modeHint(op);
        return hint.isEmpty() ? message : message + "\n" + hint;
    }

    public SLExpression unary(JMLOperator unaryOp, SLExpression arg) {
        try {
            SLExpression result = overloadedFunctionHandler.build(unaryOp, arg, null);
            if (result == null) {
                String message = String.format(
                    "Operator '%s' is not defined for an operand of type '%s' (in '%s %s').",
                    unaryOp.getImage(), typeName(arg), unaryOp.getImage(), describe(arg));
                throw exc.createException0(withModeHint(message, unaryOp));
            }
            return result;
        } catch (SLTranslationException e) {
            throw exc.createException0("Error while converting a unary expression", e);
        }
    }

    /**
     * Renders an operand of a JML operation for a user-facing error message: the readable
     * (pretty-printed) source expression rather than the internal term representation - e.g.
     * {@code right + left} and {@code 1} instead of {@code add(right,left)} and {@code Z(1(#))}.
     */
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private String describe(SLExpression expr) {
        if (expr.getTerm() != null) {
            return LogicPrinter.quickPrintTerm(expr.getTerm(), services);
        }
        return typeName(expr);
    }

    /**
     * @return the readable name of the operand's type, or {@code "?"} if it is unknown.
     */
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    private static String typeName(SLExpression expr) {
        return expr.getType() != null ? expr.getType().getName() : "?";
    }


    private interface UnboundedNumericalQuantifier {
        JTerm apply(KeYJavaType declsType, boolean nullable, ImmutableList<LogicVariable> qvs,
                JTerm range, JTerm body);
    }

    private interface BoundedNumericalQuantifier {
        JTerm apply(QuantifiableVariable qv, JTerm lo, JTerm hi, JTerm body);
    }

    /** Builds the location set for one element of an array, e.g. all fields or a specific index. */
    @FunctionalInterface
    private interface ElementAccess {
        JTerm apply(JTerm element);
    }
    // endregion


    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    public @NonNull SLExpression arrayRef(@Nullable SLExpression receiver,
            String fullyQualifiedName, SLExpression rangeFrom, SLExpression rangeTo) {
        SLExpression result;
        try {
            if (receiver == null) {
                throw exc.createException0(format("Array \"{0}\" not found.", fullyQualifiedName));
            } else if (receiver.isType()) {
                throw exc.createException0(
                    format("Error in array expression: \"{0}\" is a type.", fullyQualifiedName));
            } else if (receiver.getType() == null) {
                // A wildcard index turned the receiver into a location set (e.g. a[*]);
                // the index has to be applied to every element of that set.
                result = translateLocationSetReference(
                    java.util.Objects.requireNonNull(receiver.getTerm()), rangeFrom, rangeTo);
                return result;
            } else if (!(receiver.getType().getJavaType() instanceof ArrayType
                    || java.util.Objects.requireNonNull(receiver.getType().getJavaType())
                            .equals(PrimitiveType.JAVA_SEQ))) {
                throw exc.createException0(
                    format("Cannot access {0} as an array.", receiver.getTerm()));
            }

            // arrays
            if (receiver.getType().getJavaType() instanceof ArrayType) {
                result = translateArrayReference(receiver, rangeFrom, rangeTo);

                // sequences
            } else {
                result = translateSequenceReference(receiver, rangeFrom, rangeTo);
            }
            return result;
        } catch (TermCreationException tce) {
            throw exc.createException0(Objects.requireNonNull(tce.getMessage(), "no message"));
        }
    }

    public SLExpression translateArrayReference(SLExpression receiver,
            @Nullable SLExpression rangeFrom,
            @Nullable SLExpression rangeTo) {
        SLExpression result;
        if (rangeFrom == null) {
            // We have a star. A star includes all components of an array even
            // those out of bounds. This makes proving easier.
            JTerm t = tb.allFields(
                Objects.requireNonNull(receiver.getTerm(), "operand is no term"));
            result = new SLExpression(t);
        } else if (rangeTo != null) {
            // We have "rangeFrom .. rangeTo"
            JTerm t = tb.arrayRange(
                Objects.requireNonNull(receiver.getTerm(), "operand is no term"),
                Objects.requireNonNull(rangeFrom.getTerm(), "operand is no term"),
                Objects.requireNonNull(rangeTo.getTerm(), "operand is no term"));
            result = new SLExpression(t);
        } else {
            // We have a regular array access
            JTerm t = tb.dotArr(Objects.requireNonNull(receiver.getTerm(), "operand is no term"),
                Objects.requireNonNull(rangeFrom.getTerm(), "operand is no term"));
            ArrayType arrayType = (ArrayType) Objects.requireNonNull(
                Objects.requireNonNull(receiver.getType(), "no operand type").getJavaType(),
                "no operand java type");
            KeYJavaType elementType = Objects.requireNonNull(
                arrayType.getBaseType().getKeYJavaType(), "no element type");
            result = new SLExpression(t, elementType);
        }
        return result;
    }


    /**
     * Translates an array access whose receiver is a location set produced by a wildcard index,
     * for example the second index in {@code a[*][*]}. The access is applied to every element of
     * the location set, and the resulting location sets are joined in an infinite union.
     */
    private @NonNull SLExpression translateLocationSetReference(JTerm receiver,
            SLExpression rangeFrom, SLExpression rangeTo) {
        final LocSetLDT locSetLDT = services.getTypeConverter().getLocSetLDT();
        if (!receiver.sort().equals(locSetLDT.targetSort())) {
            throw exc.createException0(format("Cannot access {0} as an array.", receiver));
        }

        final ElementAccess access;
        if (rangeFrom == null) {
            // We have a star: all fields of every element of the location set.
            access = tb::allFields;
        } else if (rangeTo != null) {
            // We have "rangeFrom .. rangeTo".
            final JTerm lower = rangeFrom.getTerm();
            final JTerm upper = rangeTo.getTerm();
            access = element -> tb.arrayRange(element, java.util.Objects.requireNonNull(lower),
                java.util.Objects.requireNonNull(upper));
        } else {
            // We have a regular array access on every element.
            final JTerm index = rangeFrom.getTerm();
            access =
                element -> tb.singleton(element, tb.arr(java.util.Objects.requireNonNull(index)));
        }
        return new SLExpression(mapElementLocations(receiver, access));
    }

    /**
     * Applies the given access to the elements described by a location set. Location sets
     * produced by wildcard indices consist of {@code allFields} and {@code infiniteUnion} terms
     * (and possibly unions of those), which are mapped element-wise.
     */
    private @NonNull JTerm mapElementLocations(JTerm locationSet, ElementAccess access) {
        final LocSetLDT locSetLDT = services.getTypeConverter().getLocSetLDT();
        if (locationSet.op() == locSetLDT.getAllFields()) {
            return forEachArrayElement(locationSet.sub(0), null, null, access);
        } else if (locationSet.op() == locSetLDT.getArrayRange()) {
            return forEachArrayElement(locationSet.sub(0), locationSet.sub(1), locationSet.sub(2),
                access);
        } else if (locationSet.op() == locSetLDT.getInfiniteUnion()) {
            final QuantifiableVariable[] qvs =
                locationSet.boundVars().toArray(new QuantifiableVariable[0]);
            final JTerm body = locationSet.sub(0);
            final JTerm mappedBody;
            if (body.op() == IfThenElse.IF_THEN_ELSE) {
                mappedBody = tb.ife(body.sub(0), mapElementLocations(body.sub(1), access),
                    body.sub(2));
            } else {
                mappedBody = mapElementLocations(body, access);
            }
            return tb.infiniteUnion(qvs, mappedBody);
        } else if (locationSet.op() == locSetLDT.getUnion()) {
            return tb.union(mapElementLocations(locationSet.sub(0), access),
                mapElementLocations(locationSet.sub(1), access));
        }
        throw exc.createException0(format("Cannot access {0} as an array.", locationSet));
    }

    /**
     * Joins the given access over all elements of the array. Without bounds, all valid indices
     * are covered. Elements of the array must themselves be arrays, so that they can be indexed
     * again.
     */
    private @NonNull JTerm forEachArrayElement(JTerm array, @Nullable JTerm lower,
            @Nullable JTerm upper, ElementAccess access) {
        if (!(array.sort() instanceof ArraySort arraySort)
                || !(arraySort.elementSort() instanceof ArraySort)) {
            throw exc.createException0(
                format("Cannot access {0} as a multi-dimensional array.", array));
        }

        final LogicVariable index = new LogicVariable(new Name("i"),
            java.util.Objects.requireNonNull(java.util.Objects.requireNonNull(
                services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_INT)).getSort()));
        final JTerm indexTerm = tb.var(index);
        final JTerm guard;
        if (lower == null) {
            guard = tb.and(tb.leq(tb.zero(), indexTerm), tb.lt(indexTerm, tb.dotLength(array)));
        } else {
            assert upper != null;
            guard = tb.and(tb.leq(lower, indexTerm),
                tb.leq(indexTerm, java.util.Objects.requireNonNull(upper)));
        }
        return tb.infiniteUnion(new QuantifiableVariable[] { index }, guard,
            access.apply(tb.dotArr(array, indexTerm)));
    }

    public SLExpression translateSequenceReference(SLExpression receiver, SLExpression rangeFrom,
            SLExpression rangeTo) {
        if (rangeFrom == null) {
            // a star
            return new SLExpression(tb.allFields(
                Objects.requireNonNull(receiver.getTerm(), "operand is no term")));
        } else if (rangeTo != null) {
            JTerm t = tb.seqSub(Objects.requireNonNull(receiver.getTerm(), "operand is no term"),
                Objects.requireNonNull(rangeFrom.getTerm(), "operand is no term"),
                Objects.requireNonNull(rangeTo.getTerm(), "operand is no term"));
            return new SLExpression(t);
        } else {
            return seqGet(Objects.requireNonNull(receiver.getTerm(), "operand is no term"),
                Objects.requireNonNull(rangeFrom.getTerm(), "operand is no term"));
        }
    }

    public SLExpression dlKeyword(String name, ImmutableList<SLExpression> list) {
        if (name.startsWith("\\dl_")) {
            name = name.substring(4);
        }
        return translateToJDLTerm(name, list);
    }

    public SLExpression commentary(String desc, @Nullable LocationVariable selfVar,
            @Nullable LocationVariable resultVar,
            @Nullable ImmutableList<LocationVariable> paramVars, @Nullable JTerm heapAtPre) {
        // strip leading and trailing (* ... *)
        String text = desc;
        text = text.substring(2, text.length() - 2);

        // prepare namespaces
        NamespaceSet namespaces = services.getNamespaces().copy();
        Namespace<IProgramVariable> programVariables = namespaces.programVariables();

        if (heapAtPre != null && heapAtPre.op() instanceof ProgramVariable) {
            programVariables.add((ProgramVariable) heapAtPre.op());
        }

        if (selfVar != null) {
            programVariables.add(selfVar);
        }

        if (resultVar != null) {
            programVariables.add(resultVar);
        }

        if (paramVars != null) {
            for (ProgramVariable param : paramVars) {
                programVariables.add(param);
            }
        }

        SLExpression result;
        try {
            result = new SLExpression(services.getTermBuilder().parseTerm(text, namespaces));
            return result;
        } catch (ParserException ex) {
            throw exc.createException0("Cannot parse embedded JavaDL: " + text + desc, ex);
        }
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings({ "argument.type.incompatible", "dereference.of.nullable" })
    public SLExpression ite(SLExpression result, SLExpression a, SLExpression b) {
        // handle cases where a and b are of sort FORMULA and boolean respectively (which are
        // incompatible, unfortunately)
        final KeYJavaType bool = services.getTypeConverter().getBooleanType();
        JTerm aTerm = a.getType() == bool ? tb.convertToFormula(a.getTerm()) : a.getTerm();
        JTerm bTerm = b.getType() == bool ? tb.convertToFormula(b.getTerm()) : b.getTerm();

        JTerm ife = tb.ife(
            tb.convertToFormula(Objects.requireNonNull(result.getTerm(), "condition is no term")),
            Objects.requireNonNull(aTerm, "operand is no term"),
            Objects.requireNonNull(bTerm, "operand is no term"));
        if (a.getType() != null && b.getType() != null) {
            if (a.getType().equals(b.getType())) {
                // same type: obvious case
                result = new SLExpression(ife, a.getType());
            } else {
                KeYJavaType promotedType =
                    services.getTypeConverter().getPromotedType(a.getType(), b.getType());
                if (promotedType != null) {
                    // different, put compatible types: add a cast to make sure that
                    // an int is cast to a float e.g.
                    result = new SLExpression(
                        tb.cast(Objects.requireNonNull(promotedType.getSort(), "no sort of type"),
                            ife),
                        promotedType);
                } else {
                    // TODO this is an NPE in the making
                    result = new SLExpression(ife);
                }
            }
        } else {
            // TODO this is an NPE in the making
            result = new SLExpression(ife);
        }
        return result;
    }

    public SLExpression cast(KeYJavaType type, SLExpression result) {
        if (type != null) {
            if (result.isType()) {
                throw exc.createException0("Casting of type variables not (yet) supported.");
            }
            assert result.isTerm();
            Sort origSort =
                Objects.requireNonNull(result.getTerm(), "operand is no term").sort();
            Sort targetSort = type.getSort();

            if (origSort == JavaDLTheory.FORMULA) {
                // This case might occur since boolean expressions
                // get converted prematurely (see bug #1121).
                // Just check whether there is a cast to boolean.
                if (type != services.getTypeConverter().getBooleanType()) {
                    throw exc.createException0("Cannot cast from boolean to " + type + ".");
                }
            } else if (targetSort == services.getTypeConverter().getIntegerLDT().targetSort()) {
                JTerm target = Objects.requireNonNull(result.getTerm(), "operand is no term");
                if (origSort != services.getTypeConverter().getIntegerLDT().targetSort()) {
                    // first cast to int and then refine ...
                    target = tb.cast(targetSort, target);
                }
                return buildIntCastExpression(type, target);
            } else {
                return new SLExpression(
                    tb.cast(Objects.requireNonNull(type.getSort(), "no sort of type"),
                        Objects.requireNonNull(result.getTerm(), "operand is no term")),
                    type);
            }
        } else {
            throw exc.createException0("Please provide a type to cast to.");
        }
        return result;
    }

    // region equalities
    public SLExpression equivalence(SLExpression left, SLExpression right) {
        checkSLExpressions(left, right, "<==>");
        return buildEqualityTerm(left, right);
    }

    public SLExpression antivalence(SLExpression left, SLExpression right) {
        checkSLExpressions(left, right, "<=!=>");
        SLExpression eq = buildEqualityTerm(left, right);
        return new SLExpression(
            tb.not(Objects.requireNonNull(eq.getTerm(), "operand is no term")));
    }

    public SLExpression eq(SLExpression left, SLExpression right) {
        checkSLExpressions(left, right, "==");
        return buildEqualityTerm(left, right);
    }

    public SLExpression fpEq(SLExpression left, SLExpression right) {
        return new SLExpression(
            tb.fpEq(Objects.requireNonNull(left.getTerm(), "operand is no term"),
                Objects.requireNonNull(right.getTerm(), "operand is no term")));
    }

    public SLExpression fpNeq(SLExpression left, SLExpression right) {
        return new SLExpression(
            tb.not(tb.fpEq(Objects.requireNonNull(left.getTerm(), "operand is no term"),
                Objects.requireNonNull(right.getTerm(), "operand is no term"))));
    }


    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    public SLExpression neq(SLExpression left, SLExpression right) {
        checkSLExpressions(left, right, "!=");
        SLExpression eq = buildEqualityTerm(left, right);
        if (eq.getType() != null) {
            return new SLExpression(
                tb.not(Objects.requireNonNull(eq.getTerm(), "operand is no term")), eq.getType());
        } else {
            return new SLExpression(
                tb.not(Objects.requireNonNull(eq.getTerm(), "operand is no term")));
        }
    }

    private void checkSLExpressions(SLExpression left, SLExpression right, String eqSymb) {
        if (left.isType() != right.isType()) {
            throw exc.createException0("Cannot build equality expression (" + eqSymb
                + ") between term and type.\n" + "The expression was: " + left + eqSymb + right);
        }
    }

    private SLExpression buildEqualityTerm(SLExpression a, SLExpression b) {
        if (a.isTerm() && b.isTerm()) {
            return new SLExpression(buildEqualityTerm(
                Objects.requireNonNull(a.getTerm(), "operand is no term"),
                Objects.requireNonNull(b.getTerm(), "operand is no term")));
        }
        if (a.isType() && b.isType()) {
            SLExpression typeofExpr;
            SLExpression typeExpr;
            if (a.getTerm() != null) {
                typeofExpr = a;
                typeExpr = b;
            } else {
                if (b.getTerm() == null) {
                    throw exc.createException0("Type equality only supported for expressions "
                        + " of shape \"\\typeof(term) == \\type(Typename)\"");
                }
                typeofExpr = b;
                typeExpr = a;
            }

            Sort os = Objects.requireNonNull(
                Objects.requireNonNull(typeExpr.getType(), "no operand type").getSort(),
                "no sort for operand type");

            Function ioFunc =
                services.getJavaDLTheory().getExactInstanceofSymbol(os, services);
            JTerm instanceOf = tb.equals(
                tb.func(ioFunc,
                    Objects.requireNonNull(typeofExpr.getTerm(), "operand is no term")),
                tb.TRUE());
            IntegerLDT ldt = services.getTypeConverter().getIntegerLDT();
            if (os == ldt.targetSort()) {
                JTerm casted = tb.cast(ldt.targetSort(),
                    Objects.requireNonNull(typeofExpr.getTerm(), "operand is no term"));
                JTerm inType = tb.func(Objects.requireNonNull(
                    ldt.getSpecInBounds(Objects.requireNonNull(
                        Objects.requireNonNull(typeExpr.getType(),
                            "no operand type").getJavaType(),
                        "no operand java type")),
                    "no spec in bounds function"), casted);
                return new SLExpression(tb.and(instanceOf, inType));
            } else {
                return new SLExpression(instanceOf);
            }
        }
        // this should not be reached
        throw exc.createException0(
            "Equality must be between two terms or " + "two formulas, not term and formula.");
    }

    private JTerm buildEqualityTerm(JTerm a, JTerm b) {
        JTerm result;
        try {
            if (a.sort() != JavaDLTheory.FORMULA && b.sort() != JavaDLTheory.FORMULA) {
                result = tb.equals(a, b);
                // Special case so that model methods are handled better
            } else if (a.sort() == services.getTypeConverter().getBooleanLDT().targetSort()
                    && b.sort() == JavaDLTheory.FORMULA) {
                result = tb.equals(a, tb.ife(b, tb.TRUE(), tb.FALSE()));
            } else {
                result = tb.equals(tb.convertToFormula(a), tb.convertToFormula(b));
            }
            return result;
        } catch (IllegalArgumentException e) {
            throw exc.createException0("Illegal Arguments in equality expression.");
        } catch (TermCreationException e) {
            throw exc.createException0(
                "Error in equality-expression\n" + a + " == " + b.toString() + ".");
        }
    }
    // endregion

    public SLExpression bsum(SLExpression a, SLExpression b, SLExpression t, KeYJavaType declsType,
            ImmutableList<LogicVariable> declVars) {
        KeYJavaType promo = Objects.requireNonNull(t.getType(), "no operand type");
        // services.getTypeConverter().getPromotedType(declsType, t.getType());

        if (!(Objects.requireNonNull(declsType.getJavaType(), "no operand java type")
                .equals(PrimitiveType.JAVA_INT)
                || Objects.requireNonNull(declsType.getJavaType(), "no operand java type")
                        .equals(PrimitiveType.JAVA_BIGINT))) {
            throw exc.createException0("bounded sum variable must be of type int or \\bigint");
        } else if (declVars.size() != 1) {
            throw exc.createException0("bounded sum must declare exactly one variable");
        }
        LogicVariable qv = declVars.head();
        JTerm resultTerm = tb.bsum(qv,
            Objects.requireNonNull(a.getTerm(), "operand is no term"),
            Objects.requireNonNull(b.getTerm(), "operand is no term"),
            Objects.requireNonNull(t.getTerm(), "operand is no term"));
        warnings.add(new PositionedString(
            "The keyword \\bsum is deprecated and will be removed in the future.\n"
                + "Please use the standard \\sum syntax."));
        // cast to specific JML type (fixes bug #1347)
        return buildBigintTruncationExpression(promo, resultTerm);
    }

    /**
     * Truncates a bigint term to resultType depending on the spec math mode
     *
     * @param resultType the desired result type
     * @param term the term
     * @return the maybe truncated expression
     */
    private SLExpression buildBigintTruncationExpression(KeYJavaType resultType, JTerm term) {
        assert term.sort() == services.getTypeConverter().getIntegerLDT().targetSort();

        SpecMathMode mode = this.overloadedFunctionHandler.getSpecMathMode();
        if (mode == SpecMathMode.JAVA) {
            return buildIntCastExpression(resultType, term);
        } else {
            KeYJavaType bigint = Objects.requireNonNull(
                services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_BIGINT),
                "\\bigint not registered");
            return new SLExpression(term, bigint);
        }
    }

    private SLExpression buildIntCastExpression(KeYJavaType resultType, JTerm term) {
        IntegerLDT integerLDT = services.getTypeConverter().getIntegerLDT();
        try {
            Function cast = integerLDT.getSpecCast(
                Objects.requireNonNull(resultType.getJavaType(), "no operand java type"));
            if (cast != null) {
                return new SLExpression(tb.func(cast, term), resultType);
            } else {
                // \bigint does not need a spec cast
                return new SLExpression(term, resultType);
            }
        } catch (RuntimeException e) {
            throw exc.createException0(
                "Error while casting expression " + term + " to " + resultType + ".", e);
        }
    }

    public SLExpression fresh(ImmutableList<SLExpression> list,
            @Nullable Map<LocationVariable, JTerm> atPres) {
        final HeapLDT heapLDT = Objects.requireNonNull(
            services.getTypeConverter().getHeapLDT(), "heap LDT not registered");
        final LocationVariable baseHeap = heapLDT.getHeap();
        if (atPres == null || atPres.get(baseHeap) == null) {
            throw exc.createException0("\\fresh not allowed in this context");
        }

        JTerm t = tb.tt();
        final Sort objectSort = services.getJavaInfo().objectSort();
        final TypeConverter tc = services.getTypeConverter();
        for (SLExpression expr : list) {
            if (!expr.isTerm()) {
                throw exc.createException0("Expected a term, but found: " + expr);
            } else if (Objects.requireNonNull(expr.getTerm(), "operand is no term").sort()
                    .extendsTrans(objectSort)) {
                t = tb.and(t,
                    tb.equals(tb.select(tc.getBooleanLDT().targetSort(),
                        Objects.requireNonNull(atPres.get(baseHeap), "no heap in \\fresh"),
                        Objects.requireNonNull(expr.getTerm(), "operand is no term"),
                        tb.func(heapLDT.getCreated())), tb.FALSE()));
                // add non-nullness (bug #1364)
                t = tb.and(t,
                    tb.not(tb.equals(Objects.requireNonNull(expr.getTerm(), "operand is no term"),
                        tb.NULL())));
            } else if (Objects.requireNonNull(expr.getTerm(), "operand is no term").sort()
                    .extendsTrans(tc.getLocSetLDT().targetSort())) {
                t = tb.and(t, tb.subset(
                    Objects.requireNonNull(expr.getTerm(), "operand is no term"),
                    tb.freshLocs(Objects.requireNonNull(atPres.get(baseHeap),
                        "no heap in \\fresh"))));
            } else {
                throw exc.createException0("Wrong type: " + expr);
            }
        }
        return new SLExpression(t);
    }

    public SLExpression invFor(SLExpression param) {
        JTerm obj = Objects.requireNonNull(param.getTerm(), "operand is no term");
        return new SLExpression(tb.inv(obj));
    }

    public SLExpression staticInfFor(KeYJavaType kjt) {
        final JTerm term = tb.staticInv(kjt);
        return new SLExpression(term);
    }

    public SLExpression invFreeFor(SLExpression param) {
        JTerm obj = Objects.requireNonNull(param.getTerm(), "operand is no term");
        return new SLExpression(tb.invFree(obj));
    }

    public SLExpression staticInfFreeFor(KeYJavaType kjt) {
        final JTerm term = tb.staticInvFree(kjt);
        return new SLExpression(term);
    }


    public SLExpression empty(JavaInfo javaInfo) {
        return createIntersect(tb.empty(), javaInfo);
    }

    public SLExpression index() {
        final KeYJavaType t = Objects.requireNonNull(
            services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_INT),
            "int type not registered");
        return new SLExpression(tb.index(), t);
    }

    public SLExpression values() {
        return new SLExpression(tb.values(),
            java.util.Objects.requireNonNull(services.getJavaInfo()
                    .getKeYJavaType(services.getTypeConverter().getSeqLDT().targetSort())));
    }

    /**
     * Need to handle this one differently from INV_FOR since here static invariants may occur too.
     * For a static invariant, take the passed type as receiver.
     */
    public @NonNull SLExpression createInv(@Nullable JTerm selfVar, KeYJavaType targetType) {
        final boolean isStatic = selfVar == null;
        assert targetType != null || !isStatic;
        final JTerm result = isStatic ? tb.staticInv(targetType)
                : tb.inv(Objects.requireNonNull(selfVar, "no target of instance invariant"));
        return new SLExpression(result);
    }

    /**
     * Need to handle this one differently from INV_FREE_FOR since here static invariants may occur
     * too. For a static invariant, take the passed type as receiver.
     */
    public @NonNull SLExpression createInvFree(@Nullable JTerm selfVar, KeYJavaType targetType) {
        final boolean isStatic = selfVar == null;
        assert targetType != null || !isStatic;
        final JTerm result = isStatic ? tb.staticInvFree(targetType)
                : tb.invFree(Objects.requireNonNull(selfVar, "no target of instance invariant"));
        return new SLExpression(result);
    }

    public SLExpression createSeqDef(SLExpression a, SLExpression b, SLExpression t,
            KeYJavaType declsType, ImmutableList<? extends QuantifiableVariable> declVars) {
        if (!(Objects.requireNonNull(declsType.getJavaType(), "no operand java type")
                .equals(PrimitiveType.JAVA_INT)
                || Objects.requireNonNull(declsType.getJavaType(), "no operand java type")
                        .equals(PrimitiveType.JAVA_BIGINT))) {
            throw exc.createException0(
                "sequence definition variable must be of type int or \\bigint");
        } else if (declVars.size() != 1) {
            throw exc.createException0("sequence definition must declare exactly one variable");
        }
        QuantifiableVariable qv = declVars.head();
        JTerm tt = Objects.requireNonNull(t.getTerm(), "operand is no term");
        JTerm resultTerm = tb.seqDef(qv,
            Objects.requireNonNull(a.getTerm(), "operand is no term"),
            Objects.requireNonNull(b.getTerm(), "operand is no term"), ensureTerm(tt));
        final KeYJavaType seqtype = Objects.requireNonNull(
            services.getJavaInfo().getPrimitiveKeYJavaType("\\seq"),
            "sequence type not registered");
        return new SLExpression(resultTerm, seqtype);
    }

    public SLExpression createUnionF(boolean nullable,
            Pair<KeYJavaType, ImmutableList<LogicVariable>> declVars, JTerm expr,
            @Nullable JTerm guard) {
        final JavaInfo javaInfo = services.getJavaInfo();
        final JTerm restr =
            JmlTermFactory.this.typerestrict(declVars.first, nullable, declVars.second);
        guard = guard == null ? restr : tb.and(restr, guard);
        return createIntersect(tb.infiniteUnion(
            declVars.second.toArray(new QuantifiableVariable[declVars.second.size()]), guard,
            expr),
            javaInfo);
    }

    public SLExpression createUnion(JavaInfo javaInfo, JTerm t) {
        return new SLExpression(t, javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
    }

    public SLExpression createIntersect(JTerm t, JavaInfo javaInfo) {
        return new SLExpression(t, javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_LOCSET));
    }

    public JTerm createStoreRef(SLExpression expr) {
        if (expr.isTerm()) {
            JTerm t = Objects.requireNonNull(expr.getTerm(), "operand is no term");
            LocSetLDT locSetLDT = services.getTypeConverter().getLocSetLDT();
            if (t.sort().equals(locSetLDT.targetSort())
                    || t.op().equals(locSetLDT.getSingleton())) {
                return t;
            } else {
                ImmutableList<SLExpression> exprList = ImmutableList.nil();
                exprList = exprList.append(expr);
                return createLocSet(exprList);
            }
        }
        throw exc.createException0("Not a term: " + expr);
    }

    public JTerm createLocSet(ImmutableList<SLExpression> exprList) {
        ImmutableList<JTerm> singletons = ImmutableList.nil();
        for (SLExpression expr : exprList) {
            if (expr.isTerm()) {
                JTerm t = Objects.requireNonNull(expr.getTerm(), "operand is no term");
                LocSetLDT locSetLDT = services.getTypeConverter().getLocSetLDT();
                if (!t.op().equals(locSetLDT.getSingleton())) {
                    HeapLDT heapLDT = Objects.requireNonNull(
                        services.getTypeConverter().getHeapLDT(), "heap LDT not registered");
                    if (heapLDT.getSortOfSelect(t.op()) != null) {
                        final JTerm objTerm = t.sub(1);
                        final JTerm fieldTerm = t.sub(2);
                        t = tb.singleton(objTerm, fieldTerm);
                        singletons = singletons.append(t);
                    } else if (heapLDT.isFinalOp(t.op())) {
                        final JTerm objTerm = t.sub(0);
                        final JTerm fieldTerm = t.sub(1);
                        t = tb.singleton(objTerm, fieldTerm);
                        singletons = singletons.append(t);
                    } else if (t.op() instanceof ProgramVariable) {
                        // this case may happen with local variables
                        exc.addIgnoreWarning("local variable in assignable clause");
                        // Actually, KeY only talks about what is modifiable and not assignable in
                        // general, but for legacy reasons, we use the name 'assignable'.
                        LOGGER.debug("Cannot create a locset from local variable " + t + ".\n"
                            + "In this version of KeY, you do not need to put them in "
                            + "assignable clauses.");
                    } else {
                        throw exc.createException0("Cannot create a locset from " + t + ".");
                    }
                } else {
                    throw exc.createException0("Cannot create a locset of a singleton: " + expr);
                }
            } else {
                throw exc.createException0("Not a term: " + expr);
            }
        }
        return tb.union(singletons);
    }

    public SLExpression createPairwiseDisjoint(ImmutableList<JTerm> list) {
        ImmutableList<JTerm> disTerms = ImmutableList.nil();
        while (!list.isEmpty()) {
            JTerm t1 = list.head();
            list = list.tail();
            for (JTerm t2 : list) {
                JTerm dis = tb.disjoint(t1, t2);
                disTerms = disTerms.append(dis);
            }
        }
        return new SLExpression(tb.and(disTerms));
    }

    public SLExpression seqConcat(JTerm seq1, JTerm seq2) {
        final KeYJavaType seqtype = Objects.requireNonNull(
            services.getJavaInfo().getPrimitiveKeYJavaType("\\seq"),
            "sequence type not registered");
        return new SLExpression(tb.seqConcat(seq1, seq2), seqtype);
    }

    public @NonNull SLExpression seqGet(JTerm seq, JTerm idx) {
        return new SLExpression(tb.seqGet(JavaDLTheory.ANY, seq, idx));
    }

    public SLExpression seqConst(ImmutableList<SLExpression> exprList) {
        ImmutableList<JTerm> terms = ImmutableList.nil();
        for (SLExpression expr : exprList) {
            if (expr.isTerm()) {
                JTerm t = ensureTerm(
                    Objects.requireNonNull(expr.getTerm(), "operand is no term"));
                terms = terms.append(t);
            } else {
                throw exc.createException0("Not a term: " + expr);
            }
        }
        final KeYJavaType seqtype = Objects.requireNonNull(
            services.getJavaInfo().getPrimitiveKeYJavaType("\\seq"),
            "sequence type not registered");
        return new SLExpression(tb.seq(terms), seqtype);
    }

    public SLExpression seqUpd(JTerm seq, JTerm index, JTerm value) {
        return new SLExpression(tb.seqUpd(seq, index, ensureTerm(value)));
    }

    public SLExpression createIndexOf(JTerm seq, JTerm elem) {
        final KeYJavaType inttype =
            services.getJavaInfo().getPrimitiveKeYJavaType(PrimitiveType.JAVA_BIGINT);
        return new SLExpression(tb.indexOf(seq, ensureTerm(elem)), inttype);
    }

    public @NonNull JTerm createReturns(@Nullable JTerm term) {
        return term == null ? tb.tt() : tb.convertToFormula(term);
    }

    public @NonNull Pair<Label, JTerm> createContinues(@Nullable JTerm term,
            @Nullable String label) {
        return createBreaks(term, label);
    }

    // NullAway: a null label denotes "no target label"; Pair cannot express a @Nullable type
    // argument (its type variables have no @Nullable upper bound)
    @SuppressWarnings({ "NullAway", "type.arguments.not.inferred" })
    public @NonNull Pair<Label, JTerm> createBreaks(@Nullable JTerm term, @Nullable String label) {
        JTerm formula = term == null ? tb.tt() : tb.convertToFormula(term);
        Label labelName = label == null ? null : new ProgramElementName(label);
        return new Pair<>(labelName, formula);
    }


    // region clauses
    public JTerm signalsOnly(ImmutableList<KeYJavaType> signalsonly, LocationVariable excVar) {
        JTerm result = tb.ff();
        for (KeYJavaType kjt : signalsonly) {
            Function instance = services.getJavaDLTheory().getInstanceofSymbol(
                Objects.requireNonNull(kjt.getSort(), "no sort of exception type"), services);
            result = tb.or(result, tb.equals(tb.func(instance, tb.var(excVar)), tb.TRUE()));
        }

        return result;
    }

    public JTerm signals(@Nullable JTerm result, @Nullable LogicVariable eVar,
            @Nullable LocationVariable excVar, KeYJavaType excType) {
        if (result == null) {
            result = tb.tt();
        } else {
            Map /* Operator -> Operator */<LogicVariable, LocationVariable> replaceMap =
                new LinkedHashMap<>();
            if (eVar != null) {
                replaceMap.put(eVar, Objects.requireNonNull(excVar, "no exception variable"));
            }
            OpReplacer excVarReplacer = new OpReplacer(replaceMap, services.getTermFactory());

            Sort os = Objects.requireNonNull(excType.getSort(), "no sort of exception type");
            Function instance = services.getJavaDLTheory().getInstanceofSymbol(os, services);

            result = tb.imp(tb.equals(tb.func(instance,
                tb.var(Objects.requireNonNull(excVar, "no exception variable"))), tb.TRUE()),
                tb.convertToFormula(excVarReplacer.replace(result)));
        }
        return result;
    }

    public Pair<IObserverFunction, JTerm> represents(SLExpression lhs, JTerm t) {
        return new Pair<>(
            (IObserverFunction) Objects.requireNonNull(lhs.getTerm(), "operand is no term").op(),
            t);
    }

    /**
     * Translates the dependency clause ({@code accessible rhs := mby \measured_by mby}) into a
     * dependency contract.
     *
     * @param lhs left-hand side of the clause
     * @param rhs right-hand side of the clause
     * @param mby measured by term, can be omitted
     * @return {@link TranslatedDependencyContract}
     */
    public TranslatedDependencyContract depends(SLExpression lhs, JTerm rhs,
            @Nullable SLExpression mby) {
        LocationVariable heap = Objects.requireNonNull(
            services.getTypeConverter().getHeapLDT(), "heap LDT not registered").getHeap();

        if (!lhs.isTerm()) {
            throw exc.createException0(
                "Left hand side of depends clause should be a term, given:" + lhs);
        }
        final JTerm lhsTerm = Objects.requireNonNull(lhs.getTerm(), "operand is no term");

        if (!(lhsTerm.op() instanceof IObserverFunction)) {
            throw exc.createException0(
                "Left hand side of depends clause should be of type IObserverFunction, given:"
                    + lhsTerm.op().getClass());
        }

        if (lhsTerm.sub(0).op() != heap) {
            throw exc.createException0("Depends clause should be heap dependent of heap " + heap
                + ", given" + lhsTerm.sub(0).op());
        }

        return new TranslatedDependencyContract((IObserverFunction) lhsTerm.op(), rhs,
            mby == null ? null : mby.getTerm());
    }


    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public JTerm assignable(@NonNull JTerm term) {
        return accessible(term);
    }

    public JTerm accessible(@NonNull JTerm ensuresTerm) {
        BooleanLDT booleanLDT = services.getTypeConverter().getBooleanLDT();
        if (ensuresTerm.sort() == booleanLDT.targetSort()) {
            return tb.convertToFormula(ensuresTerm);
        } else {
            return ensuresTerm;
        }
    }
    // endregion

    /**
     * Create a skolem term (wrapped in SLExpression) for currently unsupported JML expressions of
     * type int.
     */
    SLExpression createSkolemExprInt(Token jmlKeyWord) {
        return skolemExprHelper(jmlKeyWord, PrimitiveType.JAVA_INT);
    }

    /**
     * Create a skolem term (wrapped in SLExpression) for currently unsupported JML expressions of
     * type long.
     */
    SLExpression createSkolemExprLong(Token jmlKeyWord) {
        return skolemExprHelper(jmlKeyWord, PrimitiveType.JAVA_LONG);
    }

    public SLExpression createSkolemExprLong(String text) {
        return skolemExprHelper(text, PrimitiveType.JAVA_LONG);
    }


    /**
     * Create a skolem term (wrapped in SLExpression) for currently unsupported JML expressions of
     * type \bigint.
     */
    SLExpression createSkolemExprBigint(Token jmlKeyWord) {
        return skolemExprHelper(jmlKeyWord, PrimitiveType.JAVA_BIGINT);
    }

    /**
     * Create a skolem term (wrapped in SLExpression) for currently unsupported JML expressions of
     * type Object.
     */
    SLExpression createSkolemExprObject(Token jmlKeyWord) {
        assert services != null;
        final KeYJavaType objType = services.getJavaInfo().getJavaLangObject();
        assert objType != null;
        return skolemExprHelper(jmlKeyWord, objType, services);
    }

    public SLExpression createSkolemExprObject(String jmlKeyWord) {
        assert services != null;
        final KeYJavaType objType = services.getJavaInfo().getJavaLangObject();
        assert objType != null;
        return skolemExprHelper(jmlKeyWord, objType, services);
    }

    /**
     * Create a nullary predicate (wrapped in SLExpression) for currently unsupported JML
     * expressions of type boolean.
     */
    public @NonNull SLExpression createSkolemExprBool(@NonNull Token jmlKeyWord) {
        return createSkolemExprBool(jmlKeyWord.getText());
    }

    public @NonNull SLExpression createSkolemExprBool(String jmlKeyWord) {
        exc.addUnderspecifiedWarning(jmlKeyWord);
        final Namespace<Function> fns = services.getNamespaces().functions();
        final String shortName = jmlKeyWord.replace("\\", "");
        int x = -1;
        Name name;
        do {
            name = new Name(shortName + "_" + ++x);
        } while (fns.lookup(name) != null);
        final Function sk = new JFunction(name, JavaDLTheory.FORMULA);
        fns.add(sk);
        final JTerm t = tb.func(sk);
        return new SLExpression(t);
    }

    /**
     * Get non-critical warnings.
     */
    public @NonNull List<PositionedString> getWarnings() {
        return new ArrayList<>(warnings);
    }

    /**
     * Get non-critical warnings.
     */
    public @NonNull String getWarningsAsString() {
        StringBuilder sb = new StringBuilder();
        for (PositionedString s : warnings) {
            sb.append(s.toString());
            sb.append("\n");
        }
        sb.deleteCharAt(sb.length() - 1);
        return sb.toString();
    }

    public SLExpression skolemExprHelper(Token jmlKeyWord, PrimitiveType type) {
        final KeYJavaType kjt = services.getJavaInfo().getPrimitiveKeYJavaType(type);
        return skolemExprHelper(jmlKeyWord, kjt, services);
    }

    public SLExpression skolemExprHelper(String jmlKeyWord, PrimitiveType type) {
        final KeYJavaType kjt = services.getJavaInfo().getPrimitiveKeYJavaType(type);
        return skolemExprHelper(kjt, services, jmlKeyWord);
    }

    public SLExpression skolemExprHelper(Token jmlKeyWord, KeYJavaType type,
            TermServices services) {
        exc.addUnderspecifiedWarning(jmlKeyWord.getText());
        final String shortName = jmlKeyWord.getText();
        return skolemExprHelper(type, services, shortName);
    }

    public SLExpression skolemExprHelper(String jmlKeyWord, KeYJavaType type,
            TermServices services) {
        exc.addUnderspecifiedWarning(jmlKeyWord);
        return skolemExprHelper(type, services, jmlKeyWord);
    }


    public @NonNull SLExpression skolemExprHelper(@NonNull KeYJavaType type,
            @NonNull TermServices services,
            @NonNull String shortName) {
        shortName = shortName.replace("\\", "");
        final Namespace<Function> fns = services.getNamespaces().functions();
        final Sort sort = Objects.requireNonNull(type.getSort(), "no sort of type");
        int x = -1;
        Name name;
        do {
            name = new Name(shortName + "_" + ++x);
        } while (fns.lookup(name) != null);
        final Function sk = new JFunction(name, sort);
        fns.add(sk);
        final JTerm t = tb.func(sk);
        return new SLExpression(t, type);
    }
    // endregion


    public SLExpression translateToJDLTerm(final String functName,
            @Nullable ImmutableList<SLExpression> list) {
        Namespace<Function> funcs = services.getNamespaces().functions();
        Named symbol = funcs.lookup(new Name(functName));

        // weigl 2021-07-20: Handling of typed parameter in functions,
        // e.g, \dl_seqGet is resolved to any::seqGet.
        if (symbol == null) {
            String typedFunName = "::" + functName;
            Optional<String> altFunc =
                funcs.allElements().stream()
                        .map(it -> it.name().toString())
                        .filter(it -> it.endsWith(typedFunName))
                        .findFirst();
            if (altFunc.isPresent()) {
                symbol = funcs.lookup(altFunc.get());
            }
        }

        if (symbol != null) {
            // Function or predicate symbol found

            assert symbol instanceof Function : "Expecting a function symbol in this namespace";
            Function function = (Function) symbol;

            JTerm[] args;
            if (list == null) {
                list = ImmutableList.nil();
            }

            JTerm heap = tb.getBaseHeap();

            // special casing "implicit heap" arguments:
            // omitting one argument means first argument is "heap"
            int i = 0;
            if (function.arity() == list.size() + 1 && function.argSort(0) == heap.sort()) {
                args = new JTerm[list.size() + 1];
                args[i++] = heap;
            } else {
                args = new JTerm[list.size()];
            }

            for (SLExpression expr : list) {
                if (!expr.isTerm()) {
                    throw exc.createException0("Expecting a term here, not: " + expr);
                }
                args[i++] = Objects.requireNonNull(expr.getTerm(), "operand is no term");
            }

            try {
                @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
                // intentional: no bound variables are used here
                JTerm resultTerm = tb.func(function, args, null);
                final KeYJavaType type =
                    services.getTypeConverter().getIntegerLDT().targetSort() == resultTerm.sort()
                            ? services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_BIGINT)
                            : services.getJavaInfo().getKeYJavaType(resultTerm.sort());
                return type == null ? new SLExpression(resultTerm)
                        : new SLExpression(resultTerm, type);
            } catch (TermCreationException ex) {
                throw exc.createException0(String.format("Cannot create term %s(%s)",
                    function.name(), MiscTools.join(args, ", ")), ex);
            }

        }

        Namespace<IProgramVariable> progVars = services.getNamespaces().programVariables();
        symbol = progVars.lookup(new Name(functName));

        if (symbol == null) {
            throw exc.createException0("Unknown escaped symbol " + functName);
        }

        assert symbol instanceof ProgramVariable : "Expecting a program variable";
        ProgramVariable pv = (ProgramVariable) symbol;
        try {
            JTerm resultTerm =
                pv instanceof ProgramConstant pc ? tb.var(pc) : tb.var(pv);
            return new SLExpression(resultTerm);
        } catch (TermCreationException ex) {
            throw exc.createException0("Cannot create term " + pv.name(), ex);
        }
    }


    /*
     * Translate a term of type \map to JavaDL, if it occurs in a JML expression.
     */
    public SLExpression translateMapExpressionToJDL(Token t,
            @Nullable ImmutableList<SLExpression> list,
            Services services) {
        return translateMapExpressionToJDL(t.getText(), list, services);
    }

    public SLExpression translateMapExpressionToJDL(String text,
            @Nullable ImmutableList<SLExpression> list,
            Services services) {
        String functName = jml2jdl.get(text);
        if (functName == null) {
            throw exc.createException0("Unknown function: " + text);
        }
        return translateToJDLTerm(functName, list);
    }

    /**
     * Provide restriction terms for the declared KeYJavaType Note that these restrictions only
     * apply to the JML to DL translation. See also
     * {@link TermBuilder#reachableValue(JTerm, KeYJavaType)}.
     */
    private @NonNull JTerm typerestrict(
            @NonNull KeYJavaType kjt, final boolean nullable,
            Iterable<LogicVariable> qvs) {
        final Type type = Objects.requireNonNull(kjt.getJavaType(), "no operand java type");
        final int arrayDepth = JMLSpecExtractor.arrayDepth(type, services);
        JTerm res = tb.tt();
        for (var qv : qvs) {
            if (type instanceof PrimitiveType) {
                if (type == PrimitiveType.JAVA_BYTE) {
                    res = tb.and(res, tb.inByte(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_SHORT) {
                    res = tb.and(res, tb.inShort(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_CHAR) {
                    res = tb.and(res, tb.inChar(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_INT) {
                    res = tb.and(res, tb.inInt(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_LONG) {
                    res = tb.and(res, tb.inLong(tb.var(qv)));
                }
                if (type == PrimitiveType.JAVA_LOCSET) {
                    res = tb.and(res, tb.disjoint(tb.var(qv), tb.freshLocs(tb.getBaseHeap())));
                }
            } else {
                // assume reference type
                if (nullable) {
                    res = tb.and(res,
                        tb.or(tb.created(tb.var(qv)), tb.equals(tb.var(qv), tb.NULL())));
                } else {
                    final JTerm nonNull =
                        arrayDepth > 0 ? tb.deepNonNull(tb.var(qv), tb.zTerm(arrayDepth))
                                : tb.not(tb.equals(tb.var(qv), tb.NULL()));
                    res = tb.and(res, tb.and(tb.created(tb.var(qv)), nonNull));
                }
            }
        }
        return res;
    }
}
