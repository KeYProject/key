/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.java.JavaAstUtils;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.expression.Assignment;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.SuperReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * Builds a chain of equations to capture the value of the {@code $enclosingThis} field in the
 * class to be created and all its enclosing classes.
 * <p>
 * The enclosing instances that a constructor stores in the object it creates. The normal form
 * {@code $init} of a constructor of an inner class stores its first parameter in the field
 * {@code $enclosingThis} of its class. The constructor called by {@code super(...)} or
 * {@code this(...)} stores the enclosing instance of its own class in the same way. The stored
 * value is known if it is a parameter of one of these normal forms or a chain of reads of
 * {@code $enclosingThis} fields on such a parameter.
 */
public final class StoredEnclosingInstances {

    private StoredEnclosingInstances() {
    }

    /**
     * Returns the formula that the enclosing instance fields of a created object hold the values
     * that its constructor stores. The formula contains one equation for each field whose value
     * is known. The reads of {@code $enclosingThis} fields refer to the current heap.
     *
     * @param constructor the constructor
     * @param self the created object
     * @param enclosingInstance the enclosing instance passed to the constructor, or null if its
     *        class is no inner class
     * @param params the arguments of the constructor
     * @param services the services
     * @return the conjunction of the equations, or null if no value is known
     */
    public static @Nullable JTerm of(IProgramMethod constructor, JTerm self,
            @Nullable JTerm enclosingInstance, ImmutableList<JTerm> params, Services services) {
        final KeYJavaType type = constructor.getContainerType();
        final List<JTerm> arguments = new ArrayList<>();
        if (enclosingInstance != null) {
            arguments.add(enclosingInstance);
        }
        arguments.addAll(params.toList());
        final IProgramMethod init = normalForm(constructor, enclosingInstance != null, services);
        if (init == null) {
            return null;
        }
        final List<JTerm> equations = new ArrayList<>();
        collect(init, type, bind(init, arguments), self, equations, services);
        return equations.isEmpty() ? null : services.getTermBuilder().and(equations);
    }

    /**
     * Returns the normal form of a constructor: the method {@code $init} of its class whose
     * parameter types are those of the constructor, preceded by the type of the enclosing
     * instance for an inner class.
     */
    private static @Nullable IProgramMethod normalForm(IProgramMethod constructor,
            boolean inner, Services services) {
        final KeYJavaType type = constructor.getContainerType();
        final List<KeYJavaType> expected = new ArrayList<>();
        if (inner) {
            expected.add(services.getJavaInfo()
                    .getAttribute(PipelineConstants.IMPLICIT_ENCLOSING_THIS, type)
                    .getKeYJavaType());
        }
        expected.addAll(constructor.getParamTypes().toList());
        for (IProgramMethod m : services.getJavaInfo().getAllProgramMethods(type)) {
            if (m.getContainerType().equals(type)
                    && m.getName().equals(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER)
                    && m.getParamTypes().toList().equals(expected)) {
                return m;
            }
        }
        return null;
    }

    private static Map<ProgramVariable, JTerm> bind(IProgramMethod init, List<JTerm> arguments) {
        final Map<ProgramVariable, JTerm> values = new HashMap<>();
        for (int i = 0; i < init.getParameterDeclarationCount() && i < arguments.size(); i++) {
            final JTerm value = arguments.get(i);
            if (value != null) {
                values.put((ProgramVariable) init.getParameterDeclarationAt(i)
                        .getVariableSpecification().getProgramVariable(),
                    value);
            }
        }
        return values;
    }

    /**
     * Adds the equations for the fields stored by {@code init} and by the constructors it calls.
     * The statements of {@code init} are processed up to the call of {@code super.$init} or
     * {@code this.$init}.
     */
    private static void collect(IProgramMethod init, KeYJavaType type,
            Map<ProgramVariable, JTerm> values, JTerm self, List<JTerm> equations,
            Services services) {
        final TermBuilder tb = services.getTermBuilder();
        final ProgramVariable field = services.getJavaInfo()
                .getAttribute(PipelineConstants.IMPLICIT_ENCLOSING_THIS, type);
        for (Statement statement : init.getBody().getBody()) {
            if (JavaAstUtils.isCopyAssignment(statement) && field != null
                    && statement instanceof Assignment<?> assignment
                    && assignment.getExpressionAt(0) instanceof FieldReference target
                    && target.getProgramVariable().equals(field)
                    && target.getReferencePrefix() instanceof ThisReference) {
                final JTerm value = value(assignment.getExpressionAt(1), values, tb);
                if (value != null) {
                    equations.add(tb.equals(tb.dot(field.sort(), self, (LocationVariable) field),
                        value));
                }
            } else if (statement instanceof LocalVariableDeclaration declaration) {
                for (VariableSpecification spec : declaration.getVariables()) {
                    final JTerm value =
                        spec.getInitializer() == null ? null
                                : value(spec.getInitializer(), values, tb);
                    if (value != null) {
                        values.put((ProgramVariable) spec.getProgramVariable(), value);
                    }
                }
            } else if (statement instanceof MethodReference call && call.getName()
                    .equals(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER)) {
                final KeYJavaType target = call.getReferencePrefix() instanceof SuperReference
                        ? services.getJavaInfo().getSuperclass(type)
                        : type;
                final ExecutionContext ec = new ExecutionContext(new TypeRef(type), null, null);
                final IProgramMethod callee = call.method(services, target, ec);
                if (callee != null) {
                    final List<JTerm> arguments = new ArrayList<>();
                    for (Expression argument : call.getArguments()) {
                        arguments.add(value(argument, values, tb));
                    }
                    collect(callee, target, bind(callee, arguments), self, equations, services);
                }
                return;
            }
        }
    }

    /**
     * Returns the value of a parameter, a local variable, or a read of an {@code $enclosingThis}
     * field on one of them. Returns null for other expressions.
     */
    private static @Nullable JTerm value(Expression expression,
            Map<ProgramVariable, JTerm> values, TermBuilder tb) {
        if (expression instanceof FieldReference read
                && read.getProgramVariable().name().toString()
                        .endsWith(PipelineConstants.IMPLICIT_ENCLOSING_THIS)
                && read.getReferencePrefix() instanceof Expression prefix) {
            final JTerm object = value(prefix, values, tb);
            return object == null ? null
                    : tb.dot(read.getProgramVariable().sort(), object,
                        (LocationVariable) read.getProgramVariable());
        }
        if (expression instanceof ProgramVariable variable) {
            return values.get(variable);
        }
        return null;
    }
}
