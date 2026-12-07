/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.speclang.HeapContext;

import org.key_project.logic.Name;
import org.key_project.logic.TermCreationException;
import org.key_project.logic.op.Function;

/**
 * Resolves calls to declared logic functions in specification expressions, e.g. the constructors,
 * selectors and functions of a JML {@code \datatype} declaration (JMLTK_GAPS §28) or any function
 * declared in the problem.
 * <p>
 * The resolver is registered last, so program members (fields, model methods, types) keep priority
 * over logic functions of the same name. A call is only resolved when the function's arity matches
 * the argument list and all arguments are terms.
 */
public final class SLFunctionResolver extends SLExpressionResolver {

    public SLFunctionResolver(JavaInfo javaInfo, SLResolverManager manager,
            KeYJavaType specInClass) {
        super(javaInfo, manager, specInClass);
    }

    @Override
    protected boolean canHandleReceiver(SLExpression receiver) {
        return receiver == null;
    }

    @Override
    protected SLExpression doResolving(SLExpression receiver, String name, SLParameters parameters)
            throws SLTranslationException {
        if (parameters == null) {
            return null;
        }
        // The parameter list carries the modifiable heaps as leading arguments (see
        // SLResolverManager.getSlParametersWithHeap); logic functions do not take a heap.
        int heapCount = HeapContext.getModifiableHeaps(services, false).size();
        var arguments = parameters.parameters().skip(heapCount);
        Function function = services.getNamespaces().functions().lookup(new Name(name));
        if (function == null || function.arity() != arguments.size()) {
            return null;
        }
        JTerm[] args = new JTerm[function.arity()];
        int i = 0;
        for (SLExpression argument : arguments) {
            if (!argument.isTerm()) {
                return null;
            }
            args[i++] = argument.getTerm();
        }
        try {
            JTerm term = services.getTermBuilder().func(function, args, null);
            KeYJavaType resultType = typeForSort(function.sort());
            // the relational/arithmetic operators need the operand type; keep the expression
            // untyped only for sorts without a KeYJavaType (the previous behaviour)
            return resultType == null ? new SLExpression(term) : new SLExpression(term, resultType);
        } catch (TermCreationException e) {
            // not applicable to these argument sorts; leave the name to the remaining resolvers
            return null;
        }
    }

    private KeYJavaType typeForSort(org.key_project.logic.sort.Sort sort) {
        String name = sort.name().toString();
        KeYJavaType logicType = services.lookupLogicType(name);
        if (logicType != null) {
            return logicType;
        }
        KeYJavaType primitive = services.getJavaInfo().getPrimitiveKeYJavaType(name);
        if (primitive != null) {
            return primitive;
        }
        return services.getJavaInfo().getKeYJavaType(name);
    }
}
