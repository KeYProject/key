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
 * Variable condition that checks whether a primitive source can be boxed by an exact boxing
 * conversion and then widened to the cast target (JLS 5.5). Unlike assignment contexts, cast
 * contexts do not allow constant narrowing before boxing, so illegal casts such as
 * {@code (Byte) 42} do not match.
 */
public final class CastBoxingConversionCondition implements VariableCondition {

    private final SchemaVariable source;
    private final SchemaVariable target;
    private final SchemaVariable wrapperType;
    private final SchemaVariable primitiveType;

    /**
     * Creates the condition.
     *
     * @param source schema variable instantiated with the primitive source expression
     * @param target schema variable instantiated with the cast target type
     * @param wrapperType schema variable bound to the wrapper type to box into
     * @param primitiveType schema variable bound to the wrapper's primitive type
     */
    public CastBoxingConversionCondition(SchemaVariable source, SchemaVariable target,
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
        ExecutionContext ec = instantiations.getExecutionContext();
        KeYJavaType sourceType = typeOf(sourceInst, services, ec);
        KeYJavaType targetType = typeOf(targetInst, services, ec);
        if (sourceType == null || targetType == null) {
            return null;
        }
        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType wrapper = AutoboxingTypeUtils.boxingWrapper(sourceType, targetType, javaInfo);
        if (wrapper == null) {
            return null;
        }
        PrimitiveType primitive = AutoboxingTypeUtils.primitiveFor(wrapper, javaInfo);
        if (primitive == null || !primitive.equals(sourceType.getJavaType())) {
            return null;
        }
        KeYJavaType primitiveKjt = javaInfo.getKeYJavaType(primitive);
        if (primitiveKjt == null) {
            return null;
        }
        MatchResultInfo result = bind(matchCond, wrapperType, wrapper, instantiations, services);
        if (result == null) {
            return null;
        }
        SVInstantiations updated = (SVInstantiations) result.getInstantiations();
        return bind(result, primitiveType, primitiveKjt, updated, services);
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
        return "\\castBoxingConversion(" + source + ", " + target + ", " + wrapperType + ", "
            + primitiveType + ")";
    }
}
