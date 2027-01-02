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
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.Switch;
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
 * Variable condition that checks whether a source is one of Java's wrapper types and binds its
 * wrapper type, unboxed primitive type and {@code value} field. The source may be an expression,
 * variable, field, type reference, switch statement (whose selector is inspected) or loop statement
 * (whose condition is inspected). This is used by compound assignment and increment rules whose
 * target keeps its wrapper type while the operation is computed on the unboxed primitive, as well
 * as by context rules such as switch selector and loop condition unboxing.
 */
public final class UnboxedTypeCondition implements VariableCondition {

    private final SchemaVariable source;
    private final SchemaVariable wrapperType;
    private final SchemaVariable primitiveType;
    private final SchemaVariable valueField;

    /**
     * Creates the condition.
     *
     * @param source schema variable instantiated with the wrapper expression, variable, field or
     *        type
     * @param wrapperType schema variable bound to the wrapper type
     * @param primitiveType schema variable bound to the unboxed primitive type
     * @param valueField schema variable bound to the wrapper's {@code value} field
     */
    public UnboxedTypeCondition(SchemaVariable source, SchemaVariable wrapperType,
            SchemaVariable primitiveType, SchemaVariable valueField) {
        this.source = source;
        this.wrapperType = wrapperType;
        this.primitiveType = primitiveType;
        this.valueField = valueField;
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

        KeYJavaType sourceType = typeOf(sourceInst, instantiations, services);
        if (sourceType == null) {
            return null;
        }
        JavaInfo javaInfo = services.getJavaInfo();
        PrimitiveType primitive = AutoboxingTypeUtils.primitiveFor(sourceType, javaInfo);
        if (primitive == null) {
            return null;
        }
        KeYJavaType primitiveKjt = javaInfo.getKeYJavaType(primitive);
        if (primitiveKjt == null) {
            return null;
        }
        ProgramVariable value = javaInfo.getAttribute("value", sourceType);
        if (value == null) {
            return null;
        }

        MatchResultInfo result =
            bind(matchCond, wrapperType, sourceType, instantiations, logicServices);
        if (result == null) {
            return null;
        }
        SVInstantiations updated = (SVInstantiations) result.getInstantiations();
        result = bind(result, primitiveType, primitiveKjt, updated, logicServices);
        if (result == null) {
            return null;
        }
        updated = (SVInstantiations) result.getInstantiations();
        return bindElement(result, valueField, value, updated, logicServices);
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

    private static @Nullable MatchResultInfo bindElement(MatchResultInfo matchCond,
            SchemaVariable sv,
            SyntaxElement element, SVInstantiations instantiations, LogicServices services) {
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
            if (instantiation instanceof Switch switchStatement) {
                Expression selector = switchStatement.getExpression();
                return selector == null ? null
                        : selector.getKeYJavaType(services,
                            instantiations.getExecutionContext());
            }
            if (instantiation instanceof LoopStatement loopStatement) {
                Expression condition = loopStatement.getGuardExpression();
                return condition == null ? null
                        : condition.getKeYJavaType(services,
                            instantiations.getExecutionContext());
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
        return "\\unboxedType(" + source + ", " + wrapperType + ", " + primitiveType + ", "
            + valueField + ")";
    }
}
