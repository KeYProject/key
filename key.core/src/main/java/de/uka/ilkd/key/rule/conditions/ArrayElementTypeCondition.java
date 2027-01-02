/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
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
 * Variable condition that binds the element type of an array variable.
 */
public final class ArrayElementTypeCondition implements VariableCondition {

    private final SchemaVariable array;
    private final SchemaVariable elementType;

    /**
     * Creates the condition.
     *
     * @param array schema variable instantiated with the array variable or expression
     * @param elementType schema variable bound to the array's element type
     */
    public ArrayElementTypeCondition(SchemaVariable array, SchemaVariable elementType) {
        this.array = array;
        this.elementType = elementType;
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement instCandidate,
            MatchResultInfo matchCond, LogicServices logicServices) {
        Services services = (Services) logicServices;
        SVInstantiations instantiations = (SVInstantiations) matchCond.getInstantiations();
        Object arrayInst = instantiations.getInstantiation(array);
        if (arrayInst == null) {
            return matchCond;
        }

        KeYJavaType arrayType = typeOf(arrayInst, instantiations, services);
        if (arrayType == null || !(arrayType.getJavaType() instanceof ArrayType javaArrayType)) {
            return null;
        }
        TypeReference baseType = javaArrayType.getBaseType();
        KeYJavaType element = baseType == null ? null : baseType.getKeYJavaType();
        if (element == null) {
            return null;
        }

        Object existing = instantiations.getInstantiation(elementType);
        if (existing == null) {
            TypeReference typeRef = KeYJavaASTFactory.typeRef(element, 0, ImmutableList.of());
            return matchCond.setInstantiations(
                instantiations.add(elementType, typeRef, logicServices));
        }
        if (existing instanceof TypeReference typeReference
                && element.equals(typeReference.getKeYJavaType())) {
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
        return "\\arrayElementType(" + array + ", " + elementType + ")";
    }
}
