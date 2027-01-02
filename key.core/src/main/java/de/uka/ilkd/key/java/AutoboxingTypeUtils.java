/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.java.ast.abstraction.ClassType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;

import org.jspecify.annotations.Nullable;

/**
 * Java-type queries for boxing, unboxing and primitive promotion conversions (JLS 5.1.2, 5.1.7,
 * 5.1.8, 5.2 and 5.6.2).
 */
public final class AutoboxingTypeUtils {
    private static final PrimitiveType[] BOXABLE_PRIMITIVES = {
        PrimitiveType.JAVA_BOOLEAN, PrimitiveType.JAVA_BYTE, PrimitiveType.JAVA_SHORT,
        PrimitiveType.JAVA_CHAR, PrimitiveType.JAVA_INT, PrimitiveType.JAVA_LONG,
        PrimitiveType.JAVA_FLOAT, PrimitiveType.JAVA_DOUBLE
    };

    private AutoboxingTypeUtils() {
    }

    /**
     * Returns the wrapper type for a primitive type, or {@code null} if the primitive is not one
     * of Java's eight wrapper-backed primitive types.
     */
    public static @Nullable KeYJavaType wrapperFor(PrimitiveType primitive, JavaInfo javaInfo) {
        if (primitive == null) {
            return null;
        }
        String wrapperName = switch (primitive.getName()) {
            case "boolean" -> "java.lang.Boolean";
            case "byte" -> "java.lang.Byte";
            case "short" -> "java.lang.Short";
            case "char" -> "java.lang.Character";
            case "int" -> "java.lang.Integer";
            case "long" -> "java.lang.Long";
            case "float" -> "java.lang.Float";
            case "double" -> "java.lang.Double";
            default -> null;
        };
        return wrapperName == null ? null : javaInfo.getKeYJavaType(wrapperName);
    }

    /**
     * Returns the primitive type unboxed from a wrapper type, or {@code null} if the type is not
     * one of Java's eight wrapper types.
     */
    public static @Nullable PrimitiveType primitiveFor(KeYJavaType wrapper, JavaInfo javaInfo) {
        if (wrapper == null) {
            return null;
        }
        for (PrimitiveType primitive : BOXABLE_PRIMITIVES) {
            KeYJavaType candidate = wrapperFor(primitive, javaInfo);
            if (candidate != null && candidate.equals(wrapper)) {
                return primitive;
            }
        }
        return null;
    }

    /**
     * Returns whether a primitive value of type {@code from} can be widened to {@code to} (JLS
     * 5.1.2). Identity counts as widening.
     */
    public static boolean isPrimitiveWidening(PrimitiveType from, PrimitiveType to) {
        if (from == null || to == null) {
            return false;
        }
        if (from.equals(to)) {
            return true;
        }
        if (from == PrimitiveType.JAVA_BOOLEAN || to == PrimitiveType.JAVA_BOOLEAN) {
            return false;
        }
        return switch (from.getName()) {
            case "byte" -> to == PrimitiveType.JAVA_SHORT || to == PrimitiveType.JAVA_INT
                    || to == PrimitiveType.JAVA_LONG || to == PrimitiveType.JAVA_FLOAT
                    || to == PrimitiveType.JAVA_DOUBLE;
            case "short", "char" -> to == PrimitiveType.JAVA_INT || to == PrimitiveType.JAVA_LONG
                    || to == PrimitiveType.JAVA_FLOAT || to == PrimitiveType.JAVA_DOUBLE;
            case "int" -> to == PrimitiveType.JAVA_LONG || to == PrimitiveType.JAVA_FLOAT
                    || to == PrimitiveType.JAVA_DOUBLE;
            case "long" -> to == PrimitiveType.JAVA_FLOAT || to == PrimitiveType.JAVA_DOUBLE;
            case "float" -> to == PrimitiveType.JAVA_DOUBLE;
            default -> false;
        };
    }

    /**
     * Returns the natural wrapper to box a primitive source into when assigning to {@code target},
     * allowing a widening reference conversion after boxing. Returns {@code null} if boxing is not
     * applicable.
     */
    public static @Nullable KeYJavaType boxingWrapper(KeYJavaType source, KeYJavaType target,
            JavaInfo javaInfo) {
        if (source == null || target == null
                || !(source.getJavaType() instanceof PrimitiveType primitive)
                || !(target.getJavaType() instanceof ClassType)) {
            return null;
        }
        KeYJavaType wrapper = wrapperFor(primitive, javaInfo);
        if (wrapper == null || !javaInfo.isSubtype(wrapper, target)) {
            return null;
        }
        return wrapper;
    }

    /**
     * Returns whether a wrapper source can be unboxed and widened to the primitive target (JLS
     * 5.1.8).
     */
    public static boolean isUnboxingConversion(KeYJavaType source, KeYJavaType target,
            JavaInfo javaInfo) {
        if (source == null || target == null
                || !(target.getJavaType() instanceof PrimitiveType targetPrimitive)) {
            return false;
        }
        PrimitiveType unboxed = primitiveFor(source, javaInfo);
        return unboxed != null && isPrimitiveWidening(unboxed, targetPrimitive);
    }

    /**
     * Returns the promoted primitive type of two numeric operands (JLS 5.6.2), or {@code null}
     * if either operand is not a Java numeric primitive type.
     */
    public static @Nullable PrimitiveType numericPromotion(PrimitiveType left,
            PrimitiveType right) {
        if (!isNumeric(left) || !isNumeric(right)) {
            return null;
        }
        if (left == PrimitiveType.JAVA_DOUBLE || right == PrimitiveType.JAVA_DOUBLE) {
            return PrimitiveType.JAVA_DOUBLE;
        }
        if (left == PrimitiveType.JAVA_FLOAT || right == PrimitiveType.JAVA_FLOAT) {
            return PrimitiveType.JAVA_FLOAT;
        }
        if (left == PrimitiveType.JAVA_LONG || right == PrimitiveType.JAVA_LONG) {
            return PrimitiveType.JAVA_LONG;
        }
        return PrimitiveType.JAVA_INT;
    }

    private static boolean isNumeric(PrimitiveType type) {
        return type == PrimitiveType.JAVA_BYTE || type == PrimitiveType.JAVA_SHORT
                || type == PrimitiveType.JAVA_CHAR || type == PrimitiveType.JAVA_INT
                || type == PrimitiveType.JAVA_LONG || type == PrimitiveType.JAVA_FLOAT
                || type == PrimitiveType.JAVA_DOUBLE;
    }

    /**
     * Returns whether assigning a primitive expression to {@code target} is a valid boxing
     * conversion in an assignment context (JLS 5.2), including constant narrowing followed by
     * boxing to {@code Byte}, {@code Short} or {@code Character}.
     */
    public static boolean isValidBoxingTarget(Expression source, KeYJavaType target,
            Services services) {
        if (source == null || target == null) {
            return false;
        }
        final KeYJavaType sourceType;
        try {
            sourceType = source.getKeYJavaType(services, null);
        } catch (RuntimeException e) {
            return false;
        }
        if (sourceType == null
                || !(sourceType.getJavaType() instanceof PrimitiveType sourcePrimitive)) {
            return false;
        }
        JavaInfo javaInfo = services.getJavaInfo();
        if (boxingWrapper(sourceType, target, javaInfo) != null) {
            return true;
        }
        PrimitiveType targetPrimitive = primitiveFor(target, javaInfo);
        if (targetPrimitive == null || !isConstantNarrowingTarget(targetPrimitive)
                || !isConstantNarrowingSource(sourcePrimitive)) {
            return false;
        }
        return services.getTypeConverter().isImplicitNarrowing(source, targetPrimitive);
    }

    private static boolean isConstantNarrowingTarget(PrimitiveType type) {
        return type == PrimitiveType.JAVA_BYTE || type == PrimitiveType.JAVA_SHORT
                || type == PrimitiveType.JAVA_CHAR;
    }

    private static boolean isConstantNarrowingSource(PrimitiveType type) {
        return type == PrimitiveType.JAVA_BYTE || type == PrimitiveType.JAVA_SHORT
                || type == PrimitiveType.JAVA_CHAR || type == PrimitiveType.JAVA_INT;
    }

    /**
     * Classification of a conditional expression according to JLS 15.25.
     */
    public enum ConditionalKind {
        /** Boolean conditional with primitive {@code boolean} result. */
        BOOLEAN,
        /** Numeric conditional with primitive result. */
        NUMERIC,
        /** One branch is {@code null} and the other is primitive; result is the wrapper. */
        NULL_PRIMITIVE,
        /** Reference conditional. */
        REFERENCE
    }

    /**
     * Result of classifying a conditional expression.
     *
     * @param kind the JLS 15.25 classification
     * @param type the resulting Java type
     */
    public record ConditionalType(ConditionalKind kind, KeYJavaType type) {
    }

    /**
     * Classifies a conditional expression according to JLS 15.25 and returns its resulting Java
     * type, or {@code null} if the operands are missing or not a valid conditional pair.
     */
    public static @Nullable ConditionalType conditionalType(Expression thenExpr,
            Expression elseExpr, Services services, @Nullable ExecutionContext ec) {
        if (thenExpr == null || elseExpr == null) {
            return null;
        }
        JavaInfo javaInfo = services.getJavaInfo();
        TypeConverter tc = services.getTypeConverter();
        KeYJavaType thenType = expressionType(thenExpr, services, ec);
        KeYJavaType elseType = expressionType(elseExpr, services, ec);
        if (thenType == null || elseType == null) {
            return null;
        }
        boolean thenNull = tc.isNullType(thenType);
        boolean elseNull = tc.isNullType(elseType);
        if (thenNull && elseNull) {
            return new ConditionalType(ConditionalKind.REFERENCE, thenType);
        }
        if (thenNull) {
            return conditionalWithNull(elseType, services, tc);
        }
        if (elseNull) {
            return conditionalWithNull(thenType, services, tc);
        }

        PrimitiveType thenPrimitive = effectivePrimitive(thenType, javaInfo);
        PrimitiveType elsePrimitive = effectivePrimitive(elseType, javaInfo);
        boolean thenIsPrimitive = thenType.getJavaType() instanceof PrimitiveType;
        boolean elseIsPrimitive = elseType.getJavaType() instanceof PrimitiveType;

        if (thenPrimitive != null && elsePrimitive != null) {
            boolean thenBoolean = thenPrimitive == PrimitiveType.JAVA_BOOLEAN;
            boolean elseBoolean = elsePrimitive == PrimitiveType.JAVA_BOOLEAN;
            if (thenBoolean || elseBoolean) {
                if (thenBoolean && elseBoolean) {
                    if (!thenIsPrimitive && !elseIsPrimitive && thenType.equals(elseType)) {
                        return new ConditionalType(ConditionalKind.REFERENCE, thenType);
                    }
                    return numericOrBoolean(ConditionalKind.BOOLEAN, PrimitiveType.JAVA_BOOLEAN,
                        javaInfo);
                }
                // A primitive or wrapper boolean paired with a non-boolean operand is neither a
                // boolean nor a numeric conditional; it is a reference conditional after boxing.
                KeYJavaType thenReference =
                    referenceOperandType(thenType, thenPrimitive, thenIsPrimitive, javaInfo);
                KeYJavaType elseReference =
                    referenceOperandType(elseType, elsePrimitive, elseIsPrimitive, javaInfo);
                return referenceConditional(thenReference, elseReference, tc, javaInfo);
            }

            if (!thenIsPrimitive && !elseIsPrimitive && thenType.equals(elseType)) {
                // Rule 1: two operands of the same wrapper type stay a reference conditional.
                return new ConditionalType(ConditionalKind.REFERENCE, thenType);
            }
            if (thenPrimitive.equals(elsePrimitive)
                    && (thenIsPrimitive || elseIsPrimitive)) {
                // Rule 1 for two primitives or rule 2 for T versus wrapping(T).
                return numericOrBoolean(ConditionalKind.NUMERIC, thenPrimitive, javaInfo);
            }
            if (isByte(thenPrimitive) && isShort(elsePrimitive)
                    || isShort(thenPrimitive) && isByte(elsePrimitive)) {
                // Rule 3.
                return numericOrBoolean(ConditionalKind.NUMERIC, PrimitiveType.JAVA_SHORT,
                    javaInfo);
            }
            if (isSmall(thenPrimitive) && isIntConstant(elseExpr, services, ec)
                    && tc.isImplicitNarrowing(elseExpr, thenPrimitive)) {
                // Rules 4 and 5 with the small-type branch first.
                return numericOrBoolean(ConditionalKind.NUMERIC, thenPrimitive, javaInfo);
            }
            if (isSmall(elsePrimitive) && isIntConstant(thenExpr, services, ec)
                    && tc.isImplicitNarrowing(thenExpr, elsePrimitive)) {
                return numericOrBoolean(ConditionalKind.NUMERIC, elsePrimitive, javaInfo);
            }
            PrimitiveType promoted = numericPromotion(thenPrimitive, elsePrimitive);
            if (promoted != null) {
                // Rule 6: binary numeric promotion.
                return numericOrBoolean(ConditionalKind.NUMERIC, promoted, javaInfo);
            }
            // Fall back to KeY's extended numeric promotion for \bigint and \real, matching
            // PromotedTypeCondition.binaryPromotion.
            try {
                KeYJavaType promotedKjt = tc.getPromotedType(javaInfo.getKeYJavaType(thenPrimitive),
                    javaInfo.getKeYJavaType(elsePrimitive));
                if (promotedKjt != null && promotedKjt.getJavaType() instanceof PrimitiveType p) {
                    return numericOrBoolean(ConditionalKind.NUMERIC, p, javaInfo);
                }
            } catch (RuntimeException e) {
                // Unsupported primitive pair: not a valid conditional.
            }
            return null;
        }

        if (thenPrimitive != null || elsePrimitive != null) {
            // One primitive or wrapper operand and one non-wrapper reference operand: box the
            // primitive (if necessary) and compute the least upper bound of the reference types.
            PrimitiveType primitive = thenPrimitive != null ? thenPrimitive : elsePrimitive;
            KeYJavaType referenceType = thenPrimitive != null ? elseType : thenType;
            KeYJavaType boxedType = thenPrimitive != null
                    ? referenceOperandType(thenType, primitive, thenIsPrimitive, javaInfo)
                    : referenceOperandType(elseType, primitive, elseIsPrimitive, javaInfo);
            return referenceConditional(boxedType, referenceType, tc, javaInfo);
        }

        return referenceConditional(thenType, elseType, tc, javaInfo);
    }

    /**
     * Returns the reference type a conditional operand contributes to a reference conditional:
     * primitive operands are boxed to their natural wrapper, reference operands stay unchanged.
     */
    private static @Nullable KeYJavaType referenceOperandType(KeYJavaType type,
            PrimitiveType effectivePrimitive, boolean isPrimitive, JavaInfo javaInfo) {
        if (!isPrimitive) {
            return type;
        }
        return wrapperFor(effectivePrimitive, javaInfo);
    }

    /**
     * Computes the result of a JLS 15.25 reference conditional expression from the two reference
     * operand types (primitive operands must already have been boxed). If neither operand type is
     * assignable to the other, the least upper bound is computed from the common supertypes.
     */
    private static @Nullable ConditionalType referenceConditional(@Nullable KeYJavaType first,
            @Nullable KeYJavaType second, TypeConverter tc, JavaInfo javaInfo) {
        if (first == null || second == null) {
            return null;
        }
        boolean firstNull = tc.isNullType(first);
        boolean secondNull = tc.isNullType(second);
        if (firstNull && secondNull) {
            return new ConditionalType(ConditionalKind.REFERENCE, first);
        }
        if (firstNull) {
            return tc.isReferenceType(second)
                    ? new ConditionalType(ConditionalKind.REFERENCE, second)
                    : null;
        }
        if (secondNull) {
            return tc.isReferenceType(first)
                    ? new ConditionalType(ConditionalKind.REFERENCE, first)
                    : null;
        }
        if (!tc.isReferenceType(first) || !tc.isReferenceType(second)) {
            return null;
        }
        if (first.equals(second) || tc.isIdentical(first, second)) {
            return new ConditionalType(ConditionalKind.REFERENCE, first);
        }
        if (isAssignableTo(first, second, tc)) {
            return new ConditionalType(ConditionalKind.REFERENCE, second);
        }
        if (isAssignableTo(second, first, tc)) {
            return new ConditionalType(ConditionalKind.REFERENCE, first);
        }
        KeYJavaType lub = leastUpperBound(first, second, tc, javaInfo);
        return lub == null ? null : new ConditionalType(ConditionalKind.REFERENCE, lub);
    }

    /**
     * Computes a common supertype of two reference types. KeY has no intersection types, so when
     * several incomparable common supertypes exist (for example for {@code Integer} and
     * {@code String}), {@code java.lang.Object} is used.
     */
    private static @Nullable KeYJavaType leastUpperBound(KeYJavaType first, KeYJavaType second,
            TypeConverter tc, JavaInfo javaInfo) {
        List<KeYJavaType> common = new ArrayList<>();
        List<KeYJavaType> firstSupertypes = supertypes(first, javaInfo);
        List<KeYJavaType> secondSupertypes = supertypes(second, javaInfo);
        for (KeYJavaType candidate : firstSupertypes) {
            if (candidate != null && tc.isReferenceType(candidate)
                    && !common.contains(candidate) && secondSupertypes.contains(candidate)) {
                common.add(candidate);
            }
        }

        KeYJavaType minimal = null;
        for (KeYJavaType candidate : common) {
            boolean hasMoreSpecific = false;
            for (KeYJavaType other : common) {
                if (!candidate.equals(other) && isAssignableTo(other, candidate, tc)) {
                    hasMoreSpecific = true;
                    break;
                }
            }
            if (!hasMoreSpecific) {
                if (minimal != null) {
                    // Multiple incomparable minimal common supertypes: KeY cannot express the
                    // intersection type, so fall back to java.lang.Object below.
                    minimal = null;
                    break;
                }
                minimal = candidate;
            }
        }
        if (minimal != null) {
            return minimal;
        }
        KeYJavaType object = javaInfo.getJavaLangObject();
        if (object != null && tc.isReferenceType(object)) {
            return object;
        }
        return common.isEmpty() ? null : common.get(0);
    }

    private static boolean isAssignableTo(KeYJavaType from, KeYJavaType to, TypeConverter tc) {
        if (from == null || to == null || from.getJavaType() == null
                || to.getJavaType() == null) {
            return false;
        }
        return from.equals(to) || tc.isWidening(from, to);
    }

    private static List<KeYJavaType> supertypes(KeYJavaType type, JavaInfo javaInfo) {
        List<KeYJavaType> result = new ArrayList<>();
        result.add(type);
        try {
            List<KeYJavaType> declared = javaInfo.getAllSupertypes(type);
            if (declared != null) {
                for (KeYJavaType supertype : declared) {
                    if (supertype != null && !result.contains(supertype)) {
                        result.add(supertype);
                    }
                }
            }
        } catch (RuntimeException e) {
            // Fall back to the operand itself; java.lang.Object is tried by the caller.
        }
        return result;
    }

    private static @Nullable ConditionalType conditionalWithNull(KeYJavaType otherType,
            Services services, TypeConverter tc) {
        if (otherType.getJavaType() instanceof PrimitiveType primitive) {
            KeYJavaType wrapper = wrapperFor(primitive, services.getJavaInfo());
            return wrapper == null ? null
                    : new ConditionalType(ConditionalKind.NULL_PRIMITIVE, wrapper);
        }
        if (tc.isReferenceType(otherType)) {
            return new ConditionalType(ConditionalKind.REFERENCE, otherType);
        }
        return null;
    }

    private static ConditionalType numericOrBoolean(ConditionalKind kind, PrimitiveType primitive,
            JavaInfo javaInfo) {
        return new ConditionalType(kind, javaInfo.getKeYJavaType(primitive));
    }

    private static @Nullable PrimitiveType effectivePrimitive(KeYJavaType type, JavaInfo javaInfo) {
        if (type.getJavaType() instanceof PrimitiveType primitive) {
            return primitive;
        }
        return primitiveFor(type, javaInfo);
    }

    private static boolean isIntConstant(Expression expression, Services services,
            @Nullable ExecutionContext ec) {
        KeYJavaType type = expressionType(expression, services, ec);
        return type != null && type.getJavaType() == PrimitiveType.JAVA_INT;
    }

    private static boolean isSmall(PrimitiveType primitive) {
        return primitive == PrimitiveType.JAVA_BYTE || primitive == PrimitiveType.JAVA_SHORT
                || primitive == PrimitiveType.JAVA_CHAR;
    }

    private static boolean isByte(PrimitiveType primitive) {
        return primitive == PrimitiveType.JAVA_BYTE;
    }

    private static boolean isShort(PrimitiveType primitive) {
        return primitive == PrimitiveType.JAVA_SHORT;
    }

    private static @Nullable KeYJavaType expressionType(Expression expression, Services services,
            @Nullable ExecutionContext ec) {
        try {
            return expression.getKeYJavaType(services, ec);
        } catch (RuntimeException e) {
            return null;
        }
    }

}
