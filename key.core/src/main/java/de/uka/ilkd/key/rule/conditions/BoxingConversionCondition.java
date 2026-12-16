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
 * Variable condition that checks whether a primitive source expression can be boxed (and widened by
 * reference) into a target type. On success it binds the wrapper type to box into and the
 * primitive type to cast the source to before calling {@code valueOf}.
 */
public final class BoxingConversionCondition implements VariableCondition {

    private final SchemaVariable source;
    private final SchemaVariable target;
    private final SchemaVariable wrapperType;
    private final SchemaVariable primitiveType;

    /**
     * Creates the condition.
     *
     * @param source schema variable instantiated with the primitive source expression
     * @param target schema variable instantiated with the target variable, field, expression or
     *        type
     * @param wrapperType schema variable bound to the wrapper type to box into
     * @param primitiveType schema variable bound to the primitive type of the wrapper
     */
    public BoxingConversionCondition(SchemaVariable source, SchemaVariable target,
            SchemaVariable wrapperType, SchemaVariable primitiveType) {
        this.source = source;
        this.target = target;
        this.wrapperType = wrapperType;
        this.primitiveType = primitiveType;
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement instCandidate,
            MatchResultInfo matchCond, LogicServices logicServices) {
        Services services = (Services) logicServices;
        SVInstantiations instantiations = (SVInstantiations) matchCond.getInstantiations();
        Object sourceInst = instantiations.getInstantiation(source);
        Object targetInst = instantiations.getInstantiation(target);
        if (sourceInst == null || targetInst == null) {
            return matchCond;
        }

        KeYJavaType sourceType = typeOf(sourceInst, instantiations, services);
        KeYJavaType targetType = typeOf(targetInst, instantiations, services);
        if (sourceType == null || targetType == null) {
            return null;
        }

        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType wrapper = AutoboxingTypeUtils.boxingWrapper(sourceType, targetType, javaInfo);
        if (wrapper == null && sourceInst instanceof Expression sourceExpression
                && AutoboxingTypeUtils.isValidBoxingTarget(sourceExpression, targetType,
                    services)) {
            wrapper = targetType;
        }
        if (wrapper == null) {
            return null;
        }

        PrimitiveType primitive = AutoboxingTypeUtils.primitiveFor(wrapper, javaInfo);
        if (primitive == null) {
            return null;
        }
        KeYJavaType primitiveKjt = javaInfo.getKeYJavaType(primitive);
        if (primitiveKjt == null) {
            return null;
        }

        MatchResultInfo result =
            bind(matchCond, wrapperType, wrapper, instantiations, services);
        if (result == null) {
            return null;
        }
        SVInstantiations updated = (SVInstantiations) result.getInstantiations();
        result = bind(result, primitiveType, primitiveKjt, updated, services);
        return result;
    }

    private static @Nullable MatchResultInfo bind(MatchResultInfo matchCond, SchemaVariable sv,
            KeYJavaType kjt, SVInstantiations instantiations, Services services) {
        Object existing = instantiations.getInstantiation(sv);
        if (existing == null) {
            TypeReference typeRef = KeYJavaASTFactory.typeRef(kjt, 0, ImmutableList.of());
            return matchCond
                    .setInstantiations(instantiations.add(sv, typeRef, (LogicServices) services));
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
        return "\\boxingConversion(" + source + ", " + target + ", " + wrapperType + ", "
            + primitiveType + ")";
    }
}
