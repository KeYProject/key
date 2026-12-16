/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import de.uka.ilkd.key.java.ast.abstraction.ClassType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;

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
}
