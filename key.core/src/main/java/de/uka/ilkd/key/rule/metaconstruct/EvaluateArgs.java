/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;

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

/**
 * TODO
 *
 * @author N/A
 */
@TransformerMeta(name = "#evaluateArguments")
public class EvaluateArgs extends ProgramTransformer {

    /**
     * creates a typeof ProgramTransformer
     *
     * @param pe the instance of expression contained by the meta construct
     */
    public EvaluateArgs(ProgramElement pe) {
        super("#evaluateArguments", pe);
    }

    /**
     * TODO Comment.
     *
     * @param e TODO
     * @param l TODO
     * @param services TODO
     * @param ec TODO
     * @return TODO
     */
    public static ProgramVariable evaluate(Expression e, List<? super LocalVariableDeclaration> l,
            Services services, ExecutionContext ec) {

        final VariableNamer varNamer = services.getVariableNamer();
        final TypeReference t = new TypeRef(e.getKeYJavaType(services, ec));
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
            resMR = KeYJavaASTFactory.methodCall(newCalled, ((MethodReference) mr).getMethodName(),
                newArgs);
        } else if (mr instanceof New) {
            resMR = KeYJavaASTFactory.newOperator(newCalled, ((New) mr).getTypeReference(),
                newArgs);
        } else if (mr instanceof SuperConstructorReference) {
            resMR = KeYJavaASTFactory.superConstructor(mr.getReferencePrefix(), newArgs);
        } else if (mr instanceof ThisConstructorReference) {
            resMR = KeYJavaASTFactory.thisConstructor(newArgs);
        } else {
            assert false : "unexpected subclass of MethodOrConstructorReference";
            resMR = null;
        }

        final Expression result = passive
                ? KeYJavaASTFactory.passiveExpression((Expression) resMR)
                : (Expression) resMR;
        if (pe instanceof Assignment<?> a && JavaAstUtils.isCopyAssignment(a)) {
            res[res.length - 1] = KeYJavaASTFactory.assign(a.getExpressionAt(0), result);
        } else {
            res[res.length - 1] = (Statement) result;
        }

        return new ProgramElement[] { KeYJavaASTFactory.block(res) };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
