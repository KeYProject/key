/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;
import java.util.Objects;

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
import de.uka.ilkd.key.java.ast.reference.MethodOrConstructorReference;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.SuperConstructorReference;
import de.uka.ilkd.key.java.ast.reference.SuperReference;
import de.uka.ilkd.key.java.ast.reference.ThisConstructorReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.VariableNamer;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The program transformer {@code #evaluateArguments}. It replaces a call by a block. The block
 * evaluates the prefix and the arguments of the call into new local variables. Its last
 * statement is the call on these variables.
 *
 * A call is a method invocation, a class instance creation expression, or an explicit
 * constructor invocation {@code this(...)} or {@code super(...)}. The block declares one variable
 * for the prefix and one for every argument, in this order. A prefix that is {@code this},
 * {@code super} or a type is kept unchanged. The call keeps its passive form {@code @(...)}. If
 * the transformed element is an assignment {@code lhs = call}, the last statement of the block
 * assigns the call to {@code lhs}.
 */
@TransformerMeta(name = "#evaluateArguments")
@NullMarked
public class EvaluateArgs extends ProgramTransformer {

    /**
     * Creates the transformer for a call.
     *
     * @param pe the call, or the assignment with the call as its right side
     */
    public EvaluateArgs(ProgramElement pe) {
        super("#evaluateArguments", pe);
    }

    /**
     * Evaluates an expression into a new local variable. The declaration of the variable with the
     * expression as its initializer is added to {@code l}.
     *
     * @param e the expression
     * @param l the list to which the declaration is added
     * @param services the services
     * @param ec the execution context of {@code e}
     * @return the new variable
     */
    public static ProgramVariable evaluate(Expression e, List<? super LocalVariableDeclaration> l,
            Services services, @Nullable ExecutionContext ec) {

        final VariableNamer varNamer = services.getVariableNamer();
        final TypeReference t = new TypeRef(Objects.requireNonNull(
            e.getKeYJavaType(services, ec), "no KeYJavaType for expression " + e));
        final ProgramElementName name =
            VariableNamer.parseName(varNamer.getSuggestiveNameProposalForSchemaVariable(e));
        final ProgramVariable pv = KeYJavaASTFactory.localVariable(name, t);

        l.add(KeYJavaASTFactory.declare(pv, e, t));

        return pv;
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {

        final ExecutionContext ec = svInst.getExecutionContext();

        ProgramElement reference =
            pe instanceof Assignment<?> a && JavaAstUtils.isCopyAssignment(a) ? a.getChildAt(1)
                    : pe;
        final boolean passive = reference instanceof PassiveExpression;
        if (passive) {
            reference = ((PassiveExpression) reference).getChildAt(0);
        }
        MethodOrConstructorReference mr = (MethodOrConstructorReference) reference;

        List<Statement> evalstat = new LinkedList<>();

        final ReferencePrefix newCalled;
        final ReferencePrefix invocationTarget = mr.getReferencePrefix();

        if (invocationTarget instanceof Expression && !(invocationTarget instanceof ThisReference
                || invocationTarget instanceof SuperReference)) {
            newCalled = evaluate((Expression) invocationTarget, evalstat, services, ec);
        } else {
            newCalled = mr.getReferencePrefix();
        }

        ImmutableList<? extends Expression> args = mr.getArguments();
        Expression[] newArgs = new Expression[args.size()];
        for (int i = 0; i < args.size(); i++) {
            newArgs[i] = evaluate(args.get(i), evalstat, services, ec);
        }

        Statement[] res = new Statement[1 + evalstat.size()];
        final Iterator<Statement> it = evalstat.iterator();
        for (int i = 0; i < evalstat.size(); i++) {
            res[i] = it.next();
        }

        final MethodOrConstructorReference resMR;
        if (mr instanceof MethodReference) {
            resMR = new MethodReference(ImmutableList.asArray(newArgs),
                ((MethodReference) mr).getMethodName(),
                java.util.Objects.requireNonNull(newCalled));
        } else if (mr instanceof New) {
            resMR = KeYJavaASTFactory.newOperator(newCalled, ((New) mr).getTypeReference(),
                newArgs);
        } else if (mr instanceof SuperConstructorReference) {
            resMR = KeYJavaASTFactory.superConstructor(java.util.Objects.requireNonNull(newCalled),
                newArgs);
        } else if (mr instanceof ThisConstructorReference) {
            resMR = KeYJavaASTFactory.thisConstructor(newArgs);
        } else {
            throw new AssertionError("unexpected subclass of MethodOrConstructorReference");
        }

        // an explicit constructor invocation this(...) or super(...) is no expression
        final Statement call =
            passive ? KeYJavaASTFactory.passiveExpression((Expression) resMR) : resMR;
        if (pe instanceof Assignment<?> a && JavaAstUtils.isCopyAssignment(a)) {
            res[res.length - 1] =
                KeYJavaASTFactory.assign(java.util.Objects.requireNonNull(a.getExpressionAt(0)),
                    (Expression) call);
        } else {
            res[res.length - 1] = call;
        }

        return new ProgramElement[] { KeYJavaASTFactory.block(res) };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
