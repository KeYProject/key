/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.AutoboxingTypeUtils;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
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
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * Variable condition that computes Java unary or binary numeric/boolean promotion and binds the
 * promoted primitive type. Operands may be primitive expressions or wrapper expressions; wrappers
 * are treated as their unboxed primitive type for promotion. This condition only inspects types and
 * binds the result type; it does not rewrite expressions.
 */
public final class PromotedTypeCondition implements VariableCondition {

    private final SchemaVariable left;
    private final @Nullable SchemaVariable right;
    private final SchemaVariable promotedType;

    /**
     * Creates a unary promotion condition.
     *
     * @param operand schema variable instantiated with the operand expression or type
     * @param promotedType schema variable bound to the promoted primitive type
     */
    public PromotedTypeCondition(SchemaVariable operand, SchemaVariable promotedType) {
        this.left = operand;
        this.right = null;
        this.promotedType = promotedType;
    }

    /**
     * Creates a binary promotion condition.
     *
     * @param left schema variable instantiated with the left operand expression or type
     * @param right schema variable instantiated with the right operand expression or type
     * @param promotedType schema variable bound to the promoted primitive type
     */
    public PromotedTypeCondition(SchemaVariable left, SchemaVariable right,
            SchemaVariable promotedType) {
        this.left = left;
        this.right = right;
        this.promotedType = promotedType;
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement instCandidate,
            MatchResultInfo matchCond, LogicServices logicServices) {
        Services services = (Services) logicServices;
        SVInstantiations instantiations = (SVInstantiations) matchCond.getInstantiations();
        Object leftInst = instantiations.getInstantiation(left);
        if (leftInst == null) {
            return matchCond;
        }
        Object rightInst = null;
        if (right != null) {
            rightInst = instantiations.getInstantiation(right);
            if (rightInst == null) {
                return matchCond;
            }
        }

        JavaInfo javaInfo = services.getJavaInfo();
        PrimitiveType leftType = effectivePrimitiveType(leftInst, instantiations, services);
        if (leftType == null) {
            return null;
        }

        final PrimitiveType promoted;
        if (right == null) {
            promoted = unaryPromotion(leftType, services, javaInfo);
        } else {
            PrimitiveType rightType = effectivePrimitiveType(rightInst, instantiations, services);
            if (rightType == null) {
                return null;
            }
            promoted = binaryPromotion(leftType, rightType, services, javaInfo);
        }
        if (promoted == null) {
            return null;
        }

        KeYJavaType promotedKjt = javaInfo.getKeYJavaType(promoted);
        if (promotedKjt == null) {
            return null;
        }
        return bind(matchCond, promotedType, promotedKjt, instantiations, logicServices);
    }

    private static @Nullable PrimitiveType unaryPromotion(PrimitiveType type, Services services,
            JavaInfo javaInfo) {
        switch (type.getName()) {
            case "boolean" -> {
                return PrimitiveType.JAVA_BOOLEAN;
            }
            case "byte", "short", "char" -> {
                return PrimitiveType.JAVA_INT;
            }
            case "int" -> {
                return PrimitiveType.JAVA_INT;
            }
            case "long" -> {
                return PrimitiveType.JAVA_LONG;
            }
            case "float" -> {
                return PrimitiveType.JAVA_FLOAT;
            }
            case "double" -> {
                return PrimitiveType.JAVA_DOUBLE;
            }
            default -> {
                try {
                    KeYJavaType kjt = javaInfo.getKeYJavaType(type);
                    KeYJavaType promoted = services.getTypeConverter().getPromotedType(kjt);
                    return promoted != null && promoted.getJavaType() instanceof PrimitiveType p ? p
                            : null;
                } catch (RuntimeException e) {
                    return null;
                }
            }
        }
    }

    private static @Nullable PrimitiveType binaryPromotion(PrimitiveType left, PrimitiveType right,
            Services services, JavaInfo javaInfo) {
        if (left == PrimitiveType.JAVA_BOOLEAN || right == PrimitiveType.JAVA_BOOLEAN) {
            return left == PrimitiveType.JAVA_BOOLEAN && right == PrimitiveType.JAVA_BOOLEAN
                    ? PrimitiveType.JAVA_BOOLEAN
                    : null;
        }
        PrimitiveType promoted = AutoboxingTypeUtils.numericPromotion(left, right);
        if (promoted != null) {
            return promoted;
        }
        try {
            KeYJavaType leftKjt = javaInfo.getKeYJavaType(left);
            KeYJavaType rightKjt = javaInfo.getKeYJavaType(right);
            KeYJavaType promotedKjt =
                services.getTypeConverter().getPromotedType(leftKjt, rightKjt);
            return promotedKjt != null && promotedKjt.getJavaType() instanceof PrimitiveType p ? p
                    : null;
        } catch (RuntimeException e) {
            return null;
        }
    }

    private static @Nullable PrimitiveType effectivePrimitiveType(Object instantiation,
            SVInstantiations instantiations, Services services) {
        KeYJavaType type = typeOf(instantiation, instantiations, services);
        if (type == null) {
            return null;
        }
        if (type.getJavaType() instanceof PrimitiveType primitive) {
            return primitive;
        }
        return AutoboxingTypeUtils.primitiveFor(type, services.getJavaInfo());
    }

    private static @Nullable MatchResultInfo bind(MatchResultInfo matchCond, SchemaVariable sv,
            KeYJavaType kjt, SVInstantiations instantiations, LogicServices services) {
        Object existing = instantiations.getInstantiation(sv);
        if (existing == null) {
            TypeReference typeRef = KeYJavaASTFactory.typeRef(kjt, 0, ImmutableList.of());
            return matchCond.setInstantiations(instantiations.add(sv, typeRef, services));
        }
        if (existing instanceof TypeReference typeReference
                && kjt.equals(typeReference.getKeYJavaType())) {
            return matchCond;
        }
        return null;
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
                return services.getJavaInfo().getKeYJavaType(term.sort());
            }
        } catch (RuntimeException e) {
            return null;
        }
        return null;
    }

    @Override
    public String toString() {
        if (right == null) {
            return "\\promotedType(" + left + ", " + promotedType + ")";
        }
        return "\\promotedType(" + left + ", " + right + ", " + promotedType + ")";
    }
}
