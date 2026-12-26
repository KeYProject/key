/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.quantifierHeuristics.TriggerTreatment;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;

/**
 * Tests the costs of the instances of several quantified formulas.
 */
@SuppressWarnings("initialization.static.field.uninitialized")
public class InstantiationTest {

    private static Services services;

    @BeforeAll
    static void setUp() {
        services = HelperClassForTests.createServices();
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        declare("c", intSort);
        declare("g", intSort, intSort);
        declare("p", JavaDLTheory.FORMULA, intSort, intSort);
    }

    private static void declare(String name, Sort sort, Sort... arguments) {
        services.getNamespaces().functions().add(new JFunction(new Name(name), sort, arguments));
    }

    private static Term parse(String term) {
        return new KeyIO(services).parseExpression(term);
    }

    private static Sequent antecedent(String... formulas) {
        ImmutableList<SequentFormula> result = ImmutableList.nil();
        for (final String formula : formulas) {
            result = result.append(new SequentFormula(parse(formula)));
        }
        return JavaDLSequentKit.createAnteSequent(result);
    }

    /** Returns the cost of instantiating a formula of the antecedent with c. */
    private static RuleAppCost cost(Sequent sequent, int formula) {
        return Instantiation.computeCost(parse("c"), sequent.antecedent().get(formula).formula(),
            sequent, services, TriggerTreatment.BEST);
    }

    @Test
    void axiomsOfTheSequentApplyToEachOfItsFormulas() {
        final String first = "\\forall int x; (x <= 0 | !p(x, x) | p(x, g(x)))";
        final String second = "\\forall int x; (x <= 0 | !p(x, x) | p(g(x), x))";
        // The axiom c <= -1 proves c <= 0, so both instances are useless.
        final Sequent withAxiom = antecedent(first, second, "p(c, c)", "c <= -1");
        assertEquals(TopRuleAppCost.INSTANCE, cost(withAxiom, 0));
        assertEquals(TopRuleAppCost.INSTANCE, cost(withAxiom, 1));
        final Sequent withoutAxiom = antecedent(first, second, "p(c, c)");
        assertNotEquals(TopRuleAppCost.INSTANCE, cost(withoutAxiom, 0));
        assertNotEquals(TopRuleAppCost.INSTANCE, cost(withoutAxiom, 1));
        assertEquals(TopRuleAppCost.INSTANCE, cost(withAxiom, 1));
    }
}
