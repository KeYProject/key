/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.AutoboxingTypeUtils;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.ArrayInitializer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.LogicServices;
import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.VariableCondition;
import org.key_project.prover.rules.instantiation.MatchResultInfo;

import org.jspecify.annotations.Nullable;

/**
 * Variable condition that checks whether an array creation expression has at least one dimension
 * expression of a wrapper type that unboxes and widens to {@code int} ({@code Byte},
 * {@code Short}, {@code Character} or {@code Integer}).
 */
public final class ArrayDimensionConversionCondition implements VariableCondition {

    private final SchemaVariable arrayCreation;

    /**
     * Creates the condition.
     *
     * @param arrayCreation schema variable instantiated with the array creation expression
     */
    public ArrayDimensionConversionCondition(SchemaVariable arrayCreation) {
        this.arrayCreation = arrayCreation;
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement instCandidate,
            MatchResultInfo matchCond, LogicServices logicServices) {
        Services services = (Services) logicServices;
        SVInstantiations instantiations = (SVInstantiations) matchCond.getInstantiations();
        Object inst = instantiations.getInstantiation(arrayCreation);
        if (inst == null) {
            return matchCond;
        }
        if (!(inst instanceof NewArray newArray)) {
            return null;
        }
        return hasWrapperDimension(newArray, instantiations, services) ? matchCond : null;
    }

    private static boolean hasWrapperDimension(NewArray newArray, SVInstantiations instantiations,
            Services services) {
        for (int i = 0; i < newArray.getExpressionCount(); i++) {
            Expression expression = newArray.getExpressionAt(i);
            if (expression == null || expression instanceof ArrayInitializer) {
                continue;
            }
            KeYJavaType type = expressionType(expression, instantiations, services);
            if (type == null) {
                continue;
            }
            PrimitiveType primitive =
                AutoboxingTypeUtils.primitiveFor(type, services.getJavaInfo());
            if (primitive != null
                    && AutoboxingTypeUtils.isPrimitiveWidening(primitive, PrimitiveType.JAVA_INT)) {
                return true;
            }
        }
        return false;
    }

    private static @Nullable KeYJavaType expressionType(Expression expression,
            SVInstantiations instantiations, Services services) {
        try {
            return expression.getKeYJavaType(services, instantiations.getExecutionContext());
        } catch (RuntimeException e) {
            return null;
        }
    }

    @Override
    public String toString() {
        return "\\hasBoxedArrayDimension(" + arrayCreation + ")";
    }
}
