/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.AutoboxingTypeUtils;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.ClassType;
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
 * Variable condition that binds the natural wrapper type of a primitive expression. In the
 * four-argument form it also checks that assigning the natural wrapper to the given target (for
 * example the target of a conditional expression) is a legal reference widening, which rejects
 * constant narrowing in reference contexts.
 */
public final class PrimitiveBoxingTypeCondition implements VariableCondition {

    private final SchemaVariable source;
    private final @Nullable SchemaVariable target;
    private final SchemaVariable wrapperType;
    private final SchemaVariable primitiveType;

    /**
     * Creates the condition without a target check.
     *
     * @param source schema variable instantiated with the primitive expression
     * @param wrapperType schema variable bound to the natural wrapper type
     * @param primitiveType schema variable bound to the primitive type
     */
    public PrimitiveBoxingTypeCondition(SchemaVariable source, SchemaVariable wrapperType,
            SchemaVariable primitiveType) {
        this(source, null, wrapperType, primitiveType);
    }

    /**
     * Creates the condition and checks that the wrapper can be assigned to the target.
     *
     * @param source schema variable instantiated with the primitive expression
     * @param target schema variable instantiated with the target variable or type
     * @param wrapperType schema variable bound to the natural wrapper type
     * @param primitiveType schema variable bound to the primitive type
     */
    public PrimitiveBoxingTypeCondition(SchemaVariable source, SchemaVariable target,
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
        if (sourceInst == null) {
            return matchCond;
        }
        if (target != null && instantiations.getInstantiation(target) == null) {
            return matchCond;
        }
        ExecutionContext ec = instantiations.getExecutionContext();
        KeYJavaType sourceType = typeOf(sourceInst, services, ec);
        if (sourceType == null || !(sourceType.getJavaType() instanceof PrimitiveType primitive)) {
            return null;
        }
        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType wrapper = AutoboxingTypeUtils.wrapperFor(primitive, javaInfo);
        if (wrapper == null) {
            return null;
        }
        if (target != null) {
            Object targetInst = instantiations.getInstantiation(target);
            KeYJavaType targetType = typeOf(targetInst, services, ec);
            if (targetType == null || !(targetType.getJavaType() instanceof ClassType)
                    || !javaInfo.isSubtype(wrapper, targetType)) {
                return null;
            }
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
        return "\\primitiveBoxingType(" + source + ", "
            + (target == null ? "" : target + ", ") + wrapperType + ", " + primitiveType + ")";
    }
}
