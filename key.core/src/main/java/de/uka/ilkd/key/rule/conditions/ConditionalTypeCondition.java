/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.AutoboxingTypeUtils;
import de.uka.ilkd.key.java.AutoboxingTypeUtils.ConditionalKind;
import de.uka.ilkd.key.java.AutoboxingTypeUtils.ConditionalType;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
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
 * Variable condition that classifies a conditional expression according to JLS 15.25 and binds its
 * resulting primitive or wrapper type. It only inspects types and binds the result, never rewrites
 * expressions.
 */
public final class ConditionalTypeCondition implements VariableCondition {

    /** The kind of result a rule wants to match. */
    public enum Mode {
        /** Numeric or boolean conditional with a primitive result that needs branch conversion. */
        PRIMITIVE,
        /** Reference conditional whose result is a wrapper type. */
        REFERENCE_WRAPPER
    }

    private final SchemaVariable thenExpr;
    private final SchemaVariable elseExpr;
    private final SchemaVariable resultType;
    private final Mode mode;

    /**
     * Creates the condition.
     *
     * @param thenExpr schema variable instantiated with the then branch
     * @param elseExpr schema variable instantiated with the else branch
     * @param resultType schema variable bound to the conditional result type
     * @param mode which conditional classification to match
     */
    public ConditionalTypeCondition(SchemaVariable thenExpr, SchemaVariable elseExpr,
            SchemaVariable resultType, Mode mode) {
        this.thenExpr = thenExpr;
        this.elseExpr = elseExpr;
        this.resultType = resultType;
        this.mode = mode;
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement instCandidate,
            MatchResultInfo matchCond, LogicServices logicServices) {
        Services services = (Services) logicServices;
        SVInstantiations instantiations = (SVInstantiations) matchCond.getInstantiations();
        Object thenInst = instantiations.getInstantiation(thenExpr);
        Object elseInst = instantiations.getInstantiation(elseExpr);
        if (thenInst == null || elseInst == null) {
            return matchCond;
        }
        if (!(thenInst instanceof Expression then) || !(elseInst instanceof Expression else_)) {
            return null;
        }
        ExecutionContext ec = instantiations.getExecutionContext();
        ConditionalType conditional =
            AutoboxingTypeUtils.conditionalType(then, else_, services, ec);
        if (conditional == null) {
            return null;
        }
        KeYJavaType result = conditional.type();
        JavaInfo javaInfo = services.getJavaInfo();
        switch (mode) {
            case PRIMITIVE -> {
                if (conditional.kind() != ConditionalKind.BOOLEAN
                        && conditional.kind() != ConditionalKind.NUMERIC) {
                    return null;
                }
                if (!(result.getJavaType() instanceof PrimitiveType)) {
                    return null;
                }
                if (!needsBranchConversion(then, else_, result, services, ec)) {
                    return null;
                }
            }
            case REFERENCE_WRAPPER -> {
                if (conditional.kind() != ConditionalKind.REFERENCE) {
                    return null;
                }
                if (AutoboxingTypeUtils.primitiveFor(result, javaInfo) == null) {
                    return null;
                }
            }
            default -> throw new IllegalStateException("unknown mode: " + mode);
        }
        return bind(matchCond, resultType, result, instantiations, logicServices);
    }

    private static boolean needsBranchConversion(Expression then, Expression else_,
            KeYJavaType result, Services services, ExecutionContext ec) {
        JavaInfo javaInfo = services.getJavaInfo();
        return branchNeedsConversion(then, result, services, javaInfo, ec)
                || branchNeedsConversion(else_, result, services, javaInfo, ec);
    }

    private static boolean branchNeedsConversion(Expression branch, KeYJavaType result,
            Services services, JavaInfo javaInfo, ExecutionContext ec) {
        KeYJavaType type = typeOf(branch, services, ec);
        if (type == null) {
            return false;
        }
        if (AutoboxingTypeUtils.primitiveFor(type, javaInfo) != null) {
            return true;
        }
        if (type.getJavaType() instanceof PrimitiveType primitive) {
            return !primitive.equals(result.getJavaType());
        }
        return false;
    }

    private static @Nullable MatchResultInfo bind(MatchResultInfo matchCond, SchemaVariable sv,
            KeYJavaType kjt, SVInstantiations instantiations, LogicServices services) {
        Object existing = instantiations.getInstantiation(sv);
        if (existing == null) {
            TypeReference typeRef = KeYJavaASTFactory.typeRef(kjt, 0, ImmutableList.of());
            return matchCond.setInstantiations(
                instantiations.add(sv, typeRef, services));
        }
        if (existing instanceof TypeReference typeReference
                && kjt.equals(typeReference.getKeYJavaType())) {
            return matchCond;
        }
        return null;
    }

    private static @Nullable KeYJavaType typeOf(Object instantiation, Services services,
            ExecutionContext ec) {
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
                return expression.getKeYJavaType(services, ec);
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
        String name = mode == Mode.PRIMITIVE ? "\\conditionalPrimitiveType"
                : "\\conditionalReferenceWrapper";
        return name + "(" + thenExpr + ", " + elseExpr + ", " + resultType + ")";
    }
}
