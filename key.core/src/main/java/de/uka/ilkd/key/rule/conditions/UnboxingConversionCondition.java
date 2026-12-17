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
 * Variable condition that checks whether a wrapper source expression can be unboxed (and widened
 * according to JLS 5.1.8) into a primitive target type. On success it binds the target primitive
 * type and, if requested, the wrapper's {@code value} field.
 */
public final class UnboxingConversionCondition implements VariableCondition {

    private final SchemaVariable source;
    private final SchemaVariable target;
    private final SchemaVariable primitiveType;
    private final @Nullable SchemaVariable valueField;

    /**
     * Creates the condition without binding a wrapper field.
     *
     * @param source schema variable instantiated with the wrapper source expression
     * @param target schema variable instantiated with the primitive target variable, field,
     *        expression or type
     * @param primitiveType schema variable bound to the target primitive type
     */
    public UnboxingConversionCondition(SchemaVariable source, SchemaVariable target,
            SchemaVariable primitiveType) {
        this(source, target, primitiveType, null);
    }

    /**
     * Creates the condition and binds the wrapper's {@code value} field.
     *
     * @param source schema variable instantiated with the wrapper source expression
     * @param target schema variable instantiated with the primitive target variable, field,
     *        expression or type
     * @param primitiveType schema variable bound to the target primitive type
     * @param valueField schema variable bound to the wrapper's {@code value} field
     */
    public UnboxingConversionCondition(SchemaVariable source, SchemaVariable target,
            SchemaVariable primitiveType, SchemaVariable valueField) {
        this.source = source;
        this.target = target;
        this.primitiveType = primitiveType;
        this.valueField = valueField;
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
        if (!AutoboxingTypeUtils.isUnboxingConversion(sourceType, targetType, javaInfo)) {
            return null;
        }
        if (!(targetType.getJavaType() instanceof PrimitiveType)) {
            return null;
        }

        MatchResultInfo result =
            bindType(matchCond, primitiveType, targetType, instantiations, logicServices);
        if (result == null) {
            return null;
        }
        if (valueField != null) {
            ProgramVariable value = javaInfo.getAttribute("value", sourceType);
            if (value == null) {
                return null;
            }
            SVInstantiations updated = (SVInstantiations) result.getInstantiations();
            result = bindElement(result, valueField, value, updated, logicServices);
        }
        return result;
    }

    private static @Nullable MatchResultInfo bindType(MatchResultInfo matchCond, SchemaVariable sv,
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

    private static @Nullable MatchResultInfo bindElement(MatchResultInfo matchCond,
            SchemaVariable sv, SyntaxElement element, SVInstantiations instantiations,
            LogicServices services) {
        Object existing = instantiations.getInstantiation(sv);
        if (existing == null) {
            return matchCond.setInstantiations(instantiations.add(sv, element, services));
        }
        return existing.equals(element) ? matchCond : null;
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
        String base = "\\unboxingConversion(" + source + ", " + target + ", " + primitiveType;
        return (valueField == null ? base : base + ", " + valueField) + ")";
    }
}
