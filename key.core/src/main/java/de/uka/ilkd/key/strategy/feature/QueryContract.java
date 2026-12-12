/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.OpCollector;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.speclang.Contract.OriginalVariables;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;

import org.key_project.logic.op.Operator;

import org.jspecify.annotations.Nullable;

/**
 * Properties of the operation contracts of a query. The strategy computes the cost of the query
 * expand rule ({@code QueryExpand}) from them.
 *
 * <p>
 * The contracts are the functional operation contracts for total correctness. The rule
 * {@code UseOperationContractRule} applies them to the method call of an expanded query.
 * </p>
 *
 * @param specifiesResult true if a postcondition contains the result variable
 * @param recursive true if a precondition or a postcondition contains the query. The contracts
 *        of the queries in the preconditions and postconditions are searched as well.
 * @param recursiveOnSameArguments true if a postcondition contains the query with the self
 *        variable and the parameter variables of the contract as arguments, as in
 *        {@code ensures \result == size()}. The postcondition of an expanded query then contains
 *        the query with the same arguments.
 */
public record QueryContract(boolean specifiesResult, boolean recursive,
        boolean recursiveOnSameArguments) {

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
        final LocationVariable heap = services.getTypeConverter().getHeapLDT().getHeap();
        final int firstArgument = query.getHeapCount(services) * query.getStateCount();
        boolean specifiesResult = false;
        boolean recursiveOnSameArguments = false;
        for (FunctionalOperationContract contract : contracts(query, services)) {
            final JTerm post = contract.getEnsures(heap);
            if (post != null) {
                final OriginalVariables vars = contract.getOrigVars();
                specifiesResult |= operators(post).contains(vars.result);
                recursiveOnSameArguments |=
                    containsQueryOnVariables(post, query, vars, firstArgument);
            }
        }
        return new QueryContract(specifiesResult, isRecursive(query, heap, services),
            recursiveOnSameArguments);
    }

    /** Returns the contracts for total correctness of the method. */
    private static Iterable<FunctionalOperationContract> contracts(IProgramMethod method,
            Services services) {
        return services.getSpecificationRepository().getOperationContracts(
            method.getContainerType(), method, JModality.JavaModalityKind.DIA);
    }

    /**
     * Returns true if the term contains the query with the self variable and the parameter
     * variables as arguments.
     *
     * @param firstArgument the position of the first argument after the heaps
     */
    private static boolean containsQueryOnVariables(JTerm term, IProgramMethod query,
            OriginalVariables vars, int firstArgument) {
        if (term.op() == query) {
            int pos = firstArgument;
            boolean onVariables = true;
            if (vars.self != null) {
                onVariables = term.sub(pos++).op() == vars.self;
            }
            for (LocationVariable param : vars.params) {
                // ghost parameters are no arguments of the query
                if (pos < term.arity()) {
                    onVariables &= term.sub(pos++).op() == param;
                }
            }
            if (onVariables) {
                return true;
            }
        }
        for (JTerm sub : term.subs()) {
            if (containsQueryOnVariables(sub, query, vars, firstArgument)) {
                return true;
            }
        }
        return false;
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
            return Set.of();
        }
        final OpCollector collector = new OpCollector();
        term.execPostOrder(collector);
        return collector.ops();
    }
}
