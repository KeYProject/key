/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.java.AutoboxingCallArguments;
import de.uka.ilkd.key.java.JavaAstUtils;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.expression.Assignment;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.PassiveExpression;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.VariableNamer;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.collection.ImmutableList;

/**
 * The program transformer {@code #prepareCallArguments}. It replaces a method or constructor
 * invocation whose actual arguments need a boxing or unboxing conversion by a block that first
 * evaluates every argument into a fresh local variable of the corresponding formal parameter type.
 *
 * <p>
 * The declaration initializers are in an assignment context, so the existing lazy autoboxing
 * taclets perform the actual conversion. Afterwards the call has exact formal parameter types and
 * can be handled by a method contract without bypassing the argument conversions.
 */
@TransformerMeta(name = "#prepareCallArguments")
public final class PrepareCallArguments extends ProgramTransformer {

    /**
     * Creates the transformer.
     *
     * @param body the call, or an assignment whose right-hand side is the call
     */
    public PrepareCallArguments(ProgramElement body) {
        super("#prepareCallArguments", body);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        final ExecutionContext ec = svInst.getExecutionContext();
        final Assignment<?> assignment;
        Expression call;
        final boolean passive;

        if (pe instanceof Assignment<?> a && JavaAstUtils.isCopyAssignment(a)) {
            assignment = a;
            call = assignment.getExpressionAt(1);
            passive = call instanceof PassiveExpression;
        } else {
            assignment = null;
            call = pe instanceof Expression expression ? expression : null;
            passive = call instanceof PassiveExpression;
        }
        final Expression unwrapped = call == null ? null : AutoboxingCallArguments.unwrapCall(call);
        if (unwrapped == null) {
            return new ProgramElement[] { pe };
        }
        final IProgramMethod method =
            AutoboxingCallArguments.resolveMethod(unwrapped, services, ec);
        if (method == null) {
            return new ProgramElement[] { pe };
        }

        ImmutableList<? extends Expression> args = AutoboxingCallArguments.arguments(unwrapped);
        int parameterCount = method.getMethodDeclaration().getParameterDeclarationCount();
        if (args.size() != parameterCount) {
            return new ProgramElement[] { pe };
        }

        VariableNamer varNamer = services.getVariableNamer();
        List<LocalVariableDeclaration> declarations = new ArrayList<>();
        Expression[] newArgs = new Expression[args.size()];
        for (int i = 0; i < args.size(); i++) {
            Expression arg = args.get(i);
            TypeReference typeRef = new TypeRef(method.getParameterType(i));
            ProgramElementName name = varNamer.getTemporaryNameProposal("autoBoxArg" + i);
            ProgramVariable pv = KeYJavaASTFactory.localVariable(name, typeRef);
            declarations.add(KeYJavaASTFactory.declare(pv, arg, typeRef));
            newArgs[i] = pv;
        }

        final Expression newCall;
        if (unwrapped instanceof MethodReference methodReference) {
            newCall = KeYJavaASTFactory.methodCall(methodReference.getReferencePrefix(),
                methodReference.getMethodName(), newArgs);
        } else if (unwrapped instanceof New newExpression) {
            newCall = KeYJavaASTFactory.newOperator(newExpression.getReferencePrefix(),
                newExpression.getTypeReference(), newArgs);
        } else {
            return new ProgramElement[] { pe };
        }

        Expression finalCall = passive ? KeYJavaASTFactory.passiveExpression(newCall) : newCall;
        Statement last;
        if (assignment != null) {
            last = KeYJavaASTFactory.assign(assignment.getExpressionAt(0), finalCall);
        } else {
            last = (Statement) finalCall;
        }

        Statement[] statements = new Statement[declarations.size() + 1];
        for (int i = 0; i < declarations.size(); i++) {
            statements[i] = declarations.get(i);
        }
        statements[statements.length - 1] = last;
        return new ProgramElement[] { KeYJavaASTFactory.block(statements) };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
