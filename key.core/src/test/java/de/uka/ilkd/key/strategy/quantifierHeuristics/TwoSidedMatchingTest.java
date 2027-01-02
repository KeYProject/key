/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.HashSet;
import java.util.Objects;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.sort.ArraySort;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.quantifierHeuristics.TriggerTreatment;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the instances found by unifying the triggers of a quantified formula with another
 * quantified formula.
 */
@SuppressWarnings("initialization.static.field.uninitialized")
public class TwoSidedMatchingTest {

    private static Services services;

    @BeforeAll
    static void setUp() {
        services = HelperClassForTests.createServices();
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        final Sort heapSort =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT")
                    .targetSort();
        final Sort intArray = ArraySort.getArraySort(intSort, services.getJavaInfo().objectSort(),
            services.getJavaInfo().cloneableSort(), services.getJavaInfo().serializableSort());
        declare("c", intSort);
        declare("d", intSort);
        declare("h2", heapSort);
        declare("g", intSort, intSort);
        declare("h", heapSort);
        declare("a", intArray);
        declare("p", JavaDLTheory.FORMULA, intSort, intSort);
        declare("q", JavaDLTheory.FORMULA, intSort, intSort, intSort);
    }

    private static void declare(String name, Sort sort, Sort... arguments) {
        services.getNamespaces().functions().add(new JFunction(new Name(name), sort, arguments));
    }

    private static JTerm parse(String term) {
        return new KeyIO(services).parseExpression(term);
    }

    /** Returns the instances of the first variable of a formula found in the targets. */
    private static Set<Term> instances(String formula, String... targets) {
        final JTerm quantified = parse(formula);
        final QuantifiableVariable variable = quantified.varsBoundHere(0).get(0);
        ImmutableSet<Term> targetTerms = DefaultImmutableSet.nil();
        for (final String target : targets) {
            targetTerms = targetTerms.add(parse(target));
        }
        final Set<Term> instances = new HashSet<>();
        for (final Trigger trigger : TriggersSet.create(quantified, services).getAllTriggers()) {
            for (final Substitution substitution : trigger.getSubstitutionsFromTerms(targetTerms,
                services)) {
                instances.add(Objects.requireNonNull(
                    substitution.getSubstitutedTerm(variable), "instance"));
            }
        }
        return instances;
    }

    /** Returns the cost of instantiating the first formula of an antecedent. */
    private static RuleAppCost cost(String instance, String... antecedent) {
        ImmutableList<SequentFormula> formulas = ImmutableList.nil();
        for (final String formula : antecedent) {
            formulas = formulas.append(new SequentFormula(parse(formula)));
        }
        final Sequent sequent = JavaDLSequentKit.createAnteSequent(formulas);
        return Instantiation.computeCost(parse(instance), formulas.head().formula(), sequent,
            services, TriggerTreatment.BEST);
    }

    @Test
    void instanceDoesNotDependOnTheVariableNames() {
        // The names determine which of two metavariables the unification binds to the other.
        assertEquals(Set.of(parse("c")),
            instances("\\forall int x; p(x, x)", "\\forall int y; p(y, c)"));
        assertEquals(Set.of(parse("c")),
            instances("\\forall int y; p(y, y)", "\\forall int x; p(x, c)"));
        assertEquals(cost("c", "\\forall int x; p(x, x)", "\\forall int y; p(y, c)"),
            cost("c", "\\forall int y; p(y, y)", "\\forall int x; p(x, c)"));
    }

    @Test
    void instanceContainsTheInstantiationOfTheTargetsVariable() {
        // The unification binds y to g(x) and x to c.
        assertEquals(Set.of(parse("g(c)")),
            instances("\\forall int y; p(y, c)", "\\forall int x; p(g(x), x)"));
    }

    @Test
    void instanceContainsNoMetavariable() {
        // The literal has a derived trigger with a metavariable in place of the heap h. The
        // unification with the target leaves this metavariable without an instantiation.
        assertEquals(Set.of(parse("select<int>(h, a, arr(3))")),
            instances("\\forall int i; \\forall int j; q(select<int>(h, a, arr(j)), i, j)",
                "\\forall int y; q(y, y, 3)"));
    }

    @Test
    void elementLeavesBoundTermsWithMetavariablesToOtherElements() {
        // The first target binds y to g(v) and v to 3, the second one binds y to c.
        assertEquals(Set.of(parse("c")),
            instances("\\forall int x; \\forall int y; \\forall int z; (!q(x, y, 3) | !p(y, z))",
                "\\forall int v; q(c, g(v), v)", "p(c, c)"));
    }

    @Test
    void instantiatedMetavariablesLeaveTheCostOfOthersUnchanged() {
        // The index i + 1 matches d. This instance is derived by the integer theory.
        final String formula =
            "\\forall int i; (!p(i, c) | select<int>(h, a, arr(i + 1)) = 0 | p(i, i))";
        final String read = "select<int>(h2, a, arr(d)) = 5";
        final RuleAppCost alone = cost("-1 + d", formula, read);
        assertNotEquals(TopRuleAppCost.INSTANCE, alone);
        assertEquals(alone, cost("-1 + d", formula, read, "\\forall int x; p(g(x), x)"));
    }

    @Test
    void instantiatedMetavariablesRankBehindOthers() {
        // The second formula contains the instance c, the third one yields the instance g(c).
        final String[] antecedent = { "\\forall int y; !p(y, c)", "p(c, c) -> p(c, g(c))",
            "\\forall int x; p(g(x), x)" };
        assertTrue(cost("c", antecedent).compareTo(cost("g(c)", antecedent)) < 0);
        assertNotEquals(TopRuleAppCost.INSTANCE, cost("g(c)", antecedent));
    }
}
