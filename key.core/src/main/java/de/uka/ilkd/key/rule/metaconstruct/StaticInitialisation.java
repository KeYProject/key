/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Objects;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.transformations.pipeline.ClassInitializeMethodBuilder;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.util.Debug;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@TransformerMeta(name = "#staticInitialisation")
@NullMarked
// EISOP: this legacy code path carries null in slots declared non-null
@SuppressWarnings("override.return.invalid")
public class StaticInitialisation extends ProgramTransformer {

    public StaticInitialisation(Expression expr) {
        super("#staticInitialisation", expr);

    }

    /*
     * A null result signals that no static initialisation is necessary (the program replace
     * visitor ProgramReplaceVisitor#performActionOnProgramMetaConstruct handles this by
     * dropping the meta construct), which the ProgramTransformer API cannot express; likewise
     * the null execution context passed to MethodReference#getMethodSignature above the
     * diamond is deliberate. So the @Nullable contract violations here are intentional.
     */
    @SuppressWarnings("NullAway")
    @Override
    public ProgramElement @Nullable [] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        KeYJavaType typeToBeInitialised = null;
        if (pe instanceof FieldReference) {
            final ProgramVariable pv = ((FieldReference) pe).getProgramVariable();
            if (pv.isStatic()) {
                typeToBeInitialised = pv.getContainerType();
            } else {
                return null; // no static initialisation necessary
            }
        } else if (pe instanceof ProgramVariable pv) {
            if (pv.isStatic()) {
                typeToBeInitialised = pv.getContainerType();
            } else {
                return null; // no static initialisation necessary
            }
        } else if (pe instanceof MethodReference mr) {
            final ExecutionContext ec = Objects.requireNonNull(
                insts.getContextInstantiation(), "no context instantiation")
                    .activeStatementContext();
            final IProgramMethod m;
            final KeYJavaType mrPrefixType = mr.determineStaticPrefixType(services, ec);
            if (ec == null) {
                // in this case we are at the top level of a diamond
                // in this case we assume as scope the type of the method prefix
                m = mr.method(services, mrPrefixType, mr.getMethodSignature(services, null),
                    mrPrefixType);
            } else {
                m = mr.method(services, mr.determineStaticPrefixType(services, ec), ec);
            }
            if (m != null) {
                if (m.isStatic()) {
                    typeToBeInitialised = m.getContainerType();
                } else {
                    return null; // no static initialisation necessary
                }
            }

        } else if (pe instanceof New creation) {
            typeToBeInitialised = creation.getTypeReference().getKeYJavaType();
        } else {
            Debug.fail("static initialisation: Unexpected case in static initialisation.");
        }

        if (typeToBeInitialised == null) {
            Debug.fail("static initialisation failed");
            return null;
        }

        final MethodReference methodCall = KeYJavaASTFactory.methodCall(typeToBeInitialised,
            ClassInitializeMethodBuilder.CLASS_INITIALIZE_IDENTIFIER);

        return new ProgramElement[] { KeYJavaASTFactory.passiveExpression(methodCall) };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
