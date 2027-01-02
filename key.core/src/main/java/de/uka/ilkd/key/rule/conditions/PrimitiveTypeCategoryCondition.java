/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.LogicServices;
import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.VariableCondition;
import org.key_project.prover.rules.instantiation.MatchResultInfo;

import org.jspecify.annotations.Nullable;

/**
 * Variable condition that checks the Java primitive type category of a type reference, variable,
 * field or primitive expression. It is used to prevent conversion rules from firing for operators
 * that are illegal for the operand types, for example increments of {@code Boolean} or arithmetic
 * compound assignment on booleans.
 */
public final class PrimitiveTypeCategoryCondition implements VariableCondition {

    /** The accepted category of primitive types. */
    public enum Kind {
        /** Numeric primitive types: byte, short, char, int, long, float and double. */
        NUMERIC,
        /** Integral primitive types: byte, short, char, int and long. */
        INTEGRAL,
        /** Integral primitive types or boolean. */
        INTEGRAL_OR_BOOLEAN,
        /** The boolean primitive type. */
        BOOLEAN,
        /**
         * Integral primitive types that widen to {@code int}: byte, short, char and int.
         */
        SMALL_INTEGRAL
    }

    private final SchemaVariable type;
    private final Kind kind;

    /**
     * Creates the condition.
     *
     * @param type schema variable instantiated with a type reference, variable, field or primitive
     *        expression
     * @param kind the accepted primitive type category
     */
    public PrimitiveTypeCategoryCondition(SchemaVariable type, Kind kind) {
        this.type = type;
        this.kind = kind;
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement instCandidate,
            MatchResultInfo matchCond, LogicServices logicServices) {
        Services services = (Services) logicServices;
        SVInstantiations instantiations = (SVInstantiations) matchCond.getInstantiations();
        Object inst = instantiations.getInstantiation(type);
        if (inst == null) {
            return matchCond;
        }
        KeYJavaType javaType = typeOf(inst, instantiations, services);
        if (javaType == null || !(javaType.getJavaType() instanceof PrimitiveType primitive)) {
            return null;
        }
        return accepts(primitive) ? matchCond : null;
    }

    private boolean accepts(PrimitiveType primitive) {
        return switch (kind) {
            case NUMERIC -> isNumeric(primitive);
            case INTEGRAL -> isIntegral(primitive);
            case INTEGRAL_OR_BOOLEAN -> primitive == PrimitiveType.JAVA_BOOLEAN
                    || isIntegral(primitive);
            case BOOLEAN -> primitive == PrimitiveType.JAVA_BOOLEAN;
            case SMALL_INTEGRAL -> isSmallIntegral(primitive);
        };
    }

    private static boolean isNumeric(PrimitiveType primitive) {
        return primitive == PrimitiveType.JAVA_BYTE || primitive == PrimitiveType.JAVA_SHORT
                || primitive == PrimitiveType.JAVA_CHAR || primitive == PrimitiveType.JAVA_INT
                || primitive == PrimitiveType.JAVA_LONG || primitive == PrimitiveType.JAVA_FLOAT
                || primitive == PrimitiveType.JAVA_DOUBLE;
    }

    private static boolean isIntegral(PrimitiveType primitive) {
        return primitive == PrimitiveType.JAVA_BYTE || primitive == PrimitiveType.JAVA_SHORT
                || primitive == PrimitiveType.JAVA_CHAR || primitive == PrimitiveType.JAVA_INT
                || primitive == PrimitiveType.JAVA_LONG;
    }

    private static boolean isSmallIntegral(PrimitiveType primitive) {
        return primitive == PrimitiveType.JAVA_BYTE || primitive == PrimitiveType.JAVA_SHORT
                || primitive == PrimitiveType.JAVA_CHAR || primitive == PrimitiveType.JAVA_INT;
    }

    private static @Nullable KeYJavaType typeOf(Object instantiation,
            SVInstantiations instantiations, Services services) {
        try {
            if (instantiation instanceof TypeReference typeReference) {
                return typeReference.getKeYJavaType();
            }
            if (instantiation instanceof FieldReference fieldReference) {
                return fieldReference.getProgramVariable().getKeYJavaType();
            }
            if (instantiation instanceof ProgramVariable programVariable) {
                return programVariable.getKeYJavaType();
            }
            if (instantiation instanceof Expression expression) {
                return expression.getKeYJavaType(services, instantiations.getExecutionContext());
            }
            if (instantiation instanceof JTerm term) {
                if (term.op() instanceof ProgramVariable programVariable) {
                    return programVariable.getKeYJavaType();
                }
                JavaInfo javaInfo = services.getJavaInfo();
                return javaInfo.getKeYJavaType(term.sort());
            }
        } catch (RuntimeException e) {
            return null;
        }
        return null;
    }

    @Override
    public String toString() {
        String name = switch (kind) {
            case NUMERIC -> "\\isNumericType";
            case INTEGRAL -> "\\isIntegralType";
            case INTEGRAL_OR_BOOLEAN -> "\\isIntegralOrBooleanType";
            case BOOLEAN -> "\\isBooleanType";
            case SMALL_INTEGRAL -> "\\isSmallIntegralType";
        };
        return name + "(" + type + ")";
    }
}
