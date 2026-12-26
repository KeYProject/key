/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.OpCollector;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.Contract.OriginalVariables;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;
import de.uka.ilkd.key.speclang.infflow.InformationFlowContract;
import de.uka.ilkd.key.util.InfFlowSpec;

import org.key_project.logic.op.Operator;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Properties of the contracts of a query. The strategy computes the cost of the query expand
 * rule ({@code QueryExpand}) from them.
 *
 * <p>
 * The operation contracts are the functional operation contracts for total correctness that
 * are applicable in the proof (see {@code ProofCorrectnessMgt#isContractApplicable}). The
 * contract rule applies them to the method call of an expanded query. A query without such a
 * contract is expanded by its method body.
 * </p>
 *
 * @param specifiesResult true if a postcondition contains the result variable
 * @param recursive true if a precondition or a postcondition contains the query. The contracts
 *        of the queries in the preconditions and postconditions are searched as well.
 * @param equatesResultWithQuery true if a postcondition contains an equation between the
 *        result variable and the query on the self variable and the parameter variables, as in
 *        {@code ensures \result == size()}. By the equation the result of each invocation of
 *        the method is equal to a query term. Dependency contracts relate these terms.
 * @param determinesResult true if a determines clause of an information flow contract of the
 *        query contains the result
 */
@NullMarked
public record QueryContract(boolean specifiesResult, boolean recursive,
        boolean equatesResultWithQuery, boolean determinesResult) {

    /**
     * Returns the properties of the contracts of a query. They are computed once per proof.
     *
     * @param query the query
     * @param services the services of the proof
     * @return the properties of the contracts of the query
     */
    public static QueryContract of(IProgramMethod query, Services services) {
        final Map<IProgramMethod, QueryContract> cache =
            services.getCaches().getQueryContractCache();
        final QueryContract contract = cache.get(query);
        return contract != null ? contract
                : cache.computeIfAbsent(query, method -> create(method, services));
    }

    private static QueryContract create(IProgramMethod query, Services services) {
        final LocationVariable heap =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT").getHeap();
        final int firstArgument = query.getHeapCount(services) * query.getStateCount();
        boolean specifiesResult = false;
        boolean equatesResultWithQuery = false;
        for (FunctionalOperationContract contract : contracts(query, services)) {
            final JTerm post = contract.getEnsures(heap);
            final OriginalVariables vars = contract.getOrigVars();
            if (post != null && vars.result != null && operators(post).contains(vars.result)) {
                specifiesResult = true;
                equatesResultWithQuery |=
                    containsQueryEquation(post, query, vars, firstArgument);
            }
        }
        boolean determinesResult = false;
        for (Contract contract : services.getSpecificationRepository()
                .getContracts(Objects.requireNonNull(query.getContainerType(), "container type"),
                    query)) {
            if (contract instanceof InformationFlowContract infFlow) {
                final var result = infFlow.getResult();
                if (result != null) {
                    for (InfFlowSpec spec : infFlow.getInfFlowSpecs()) {
                        for (JTerm determined : spec.postExpressions) {
                            determinesResult |= operators(determined).contains(result.op());
                        }
                    }
                }
            }
        }
        return new QueryContract(specifiesResult, isRecursive(query, heap, services),
            equatesResultWithQuery, determinesResult);
    }

    /**
     * Returns true if the term contains an equation between the result variable and the query
     * on the self variable and the parameter variables.
     *
     * @param firstArgument the position of the first argument after the heaps
     */
    private static boolean containsQueryEquation(JTerm term, IProgramMethod query,
            OriginalVariables vars, int firstArgument) {
        if (term.op() == Equality.EQUALS
                && (term.sub(0).op() == vars.result
                        && isQueryOnVariables(term.sub(1), query, vars, firstArgument)
                        || term.sub(1).op() == vars.result
                                && isQueryOnVariables(term.sub(0), query, vars, firstArgument))) {
            return true;
        }
        for (JTerm sub : term.subs()) {
            if (containsQueryEquation(sub, query, vars, firstArgument)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Returns true if the term is the query with the self variable and the parameter variables
     * as arguments.
     */
    private static boolean isQueryOnVariables(JTerm term, IProgramMethod query,
            OriginalVariables vars, int firstArgument) {
        if (term.op() != query) {
            return false;
        }
        int pos = firstArgument;
        if (vars.self != null && term.sub(pos++).op() != vars.self) {
            return false;
        }
        for (LocationVariable param : vars.params) {
            // ghost parameters are no arguments of the query
            if (pos < term.arity() && term.sub(pos++).op() != param) {
                return false;
            }
        }
        return true;
    }

    /**
     * Returns the contracts for total correctness of the method that are applicable in the
     * proof.
     */
    private static List<FunctionalOperationContract> contracts(IProgramMethod method,
            Services services) {
        final List<FunctionalOperationContract> result = new ArrayList<>();
        final var proof = Objects.requireNonNull(services.getProof(), "proof");
        final var mgt = Objects.requireNonNull(proof.mgt(), "proof management");
        for (FunctionalOperationContract contract : services.getSpecificationRepository()
                .getOperationContracts(
                    Objects.requireNonNull(method.getContainerType(), "container type"), method,
                    JModality.JavaModalityKind.DIA)) {
            if (mgt.isContractApplicable(contract)) {
                result.add(contract);
            }
        }
        return result;
    }

    /**
     * Returns true if a precondition or a postcondition of the query contains the query. The
     * contracts of the queries in the preconditions and postconditions are searched as well.
     */
    private static boolean isRecursive(IProgramMethod query, LocationVariable heap,
            Services services) {
        final Set<IProgramMethod> visited = new HashSet<>();
        final Deque<IProgramMethod> todo = new ArrayDeque<>();
        todo.add(query);
        while (!todo.isEmpty()) {
            for (FunctionalOperationContract contract : contracts(todo.pop(), services)) {
                final Set<Operator> ops =
                    new LinkedHashSet<>(operators(contract.getRequires(heap)));
                ops.addAll(operators(contract.getEnsures(heap)));
                if (ops.contains(query)) {
                    return true;
                }
                for (Operator op : ops) {
                    if (op instanceof IProgramMethod method && visited.add(method)) {
                        todo.add(method);
                    }
                }
            }
        }
        return false;
    }

    /** Returns the operators of the term. */
    private static Set<Operator> operators(@Nullable JTerm term) {
        if (term == null) {
            return Collections.emptySet();
        }
        final OpCollector collector = new OpCollector();
        term.execPostOrder(collector);
        return collector.ops();
    }
}
