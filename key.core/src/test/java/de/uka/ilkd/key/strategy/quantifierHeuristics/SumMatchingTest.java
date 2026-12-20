/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.stream.Collectors;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;

import org.key_project.logic.Term;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.quantifierHeuristics.TriggerTreatment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests the instances found by matching a sum with a quantified variable against another sum. The
 * integer theory solves the sum for the variable.
 *
 * The first tests check the matches. Their formulas have a second variable, so that the whole atom
 * is the trigger and not the sum alone. The other tests check which matches are offered as
 * instances for a sequent, and which instance comes first.
 */
class SumMatchingTest extends AbstractTriggerTest {
    /** {@code x + a} is solved for {@code s}, but then {@code b} does not match {@code a}. */
    @Test
    void sumIsSolvedIfALaterSummandDiffers() {
        assertInstances("\\forall int x; \\forall int y; q(x + a + b, y)", "q(s + a, c)",
            "s + b * -1");
    }

    @Test
    void arrayIndexIsSolvedIfALaterSummandDiffers() {
        assertInstances(
            "\\forall int x; \\forall int y; q(select<int>(h, array, arr(x + a + b)), y)",
            "q(select<int>(h, array, arr(s + a)), c)", "s + b * -1");
    }

    @Test
    void sumWithABranchOfAnIfThenElseTermIsSolved() {
        assertInstances("\\forall int x; \\forall int y;"
            + "q(x + (\\if (x < b) \\then (a) \\else (0)) + (\\if (x < c) \\then (b) \\else (0)), y)",
            "q(s + a, c)", "s", "s + a", "s + b * -1", "s + a + b * -1");
    }

    @Test
    void sumsWithEqualSummandsMatchDirectly() {
        assertInstances("\\forall int x; \\forall int y; q(x + a, y)", "q(s + a, c)", "s");
    }

    /** The first argument binds {@code x} to {@code s}, and the second one must not change it. */
    @Test
    void sumIsNotSolvedForAVariableThatIsBoundOutside() {
        final String formula = "\\forall int x; \\forall int y; r(x, x + a + b, y)";
        assertInstances(formula, "r(s, t + a, c)");
        assertInstances(formula, "r(s, s + a + b, c)", "s");
    }

    private static String read(String array, String index) {
        return "select<int>(h, " + array + ", arr(" + index + "))";
    }

    /** Returns the instances of a formula by their costs, if a goal is to be proved from facts. */
    private static SortedMap<Long, Set<Term>> instancesByCost(String formula, String goal,
            String... facts) {
        final JTerm all = parse(formula);
        Sequent sequent = JavaDLSequentKit.getInstance().getEmptySequent()
                .addFormula(new SequentFormula(all), true, false).sequent()
                .addFormula(new SequentFormula(parse(goal)), false, false).sequent();
        for (final String fact : facts) {
            sequent =
                sequent.addFormula(new SequentFormula(parse(fact)), true, false).sequent();
        }
        final SortedMap<Long, Set<Term>> result = new TreeMap<>();
        for (final Term instance : Instantiation
                .create(all, sequent, services, TriggerTreatment.BEST).getSubstitution()) {
            final var cost = (NumberRuleAppCost) Instantiation.computeCost(instance, all, sequent,
                services, TriggerTreatment.BEST);
            result.computeIfAbsent(cost.getValue(), c -> new HashSet<>())
                    .add(normalForm(instance));
        }
        return result;
    }

    private static Set<Term> cheapest(SortedMap<Long, Set<Term>> instances) {
        return instances.firstEntry().getValue();
    }

    private static Set<Term> all(SortedMap<Long, Set<Term>> instances) {
        return instances.values().stream().flatMap(Set::stream).collect(Collectors.toSet());
    }

    private static final String INDEX = "x + (\\if (x <= c) \\then (a) \\else (1))";

    private static final String ONE_READ = "\\forall int x; p(" + read("array", INDEX) + ")";

    private static final String TWO_READS = "\\forall int x; q(" + read("array", INDEX) + ", "
        + read("other", "x + (\\if (x <= c) \\then (b) \\else (3))") + ")";

    /** States that the else-branch is the right one for the instance {@code s - 1}. */
    private static final String ELSE_BRANCH = "1 + c <= -1 + s";

    /** Only with {@code s - 1} both arguments are equal to those of the goal. */
    @Test
    void instanceWhoseLiteralClosesIsCheapest() {
        assertEquals(terms("s + -1"),
            cheapest(instancesByCost(TWO_READS,
                "q(" + read("array", "s") + ", " + read("other", "s + 2") + ")", ELSE_BRANCH)));
    }

    /** {@code s + b - 1} is larger than the index {@code s + b}, but it proves the goal. */
    @Test
    void solutionLargerThanTheIndexIsCheapestIfItsLiteralCloses() {
        assertEquals(terms("s + b + -1"),
            cheapest(instancesByCost(ONE_READ, "p(" + read("array", "s + b") + ")",
                "1 + c <= -1 + (s + b)")));
    }

    /** The branch {@code a} is chosen if {@code x <= b}, and also if {@code b < x <= c}. */
    @Test
    void branchThatOccursTwiceIsRightUnderBothConditions() {
        final String formula = "\\forall int x; p(" + read("array",
            "x + (\\if (x <= b) \\then (a) \\else (\\if (x <= c) \\then (a) \\else (1)))") + ")";
        final String goal = "p(" + read("array", "s") + ")";
        assertEquals(terms("s + a * -1"),
            cheapest(instancesByCost(formula, goal, "s + a * -1 <= b")));
        assertEquals(terms("s + a * -1"),
            cheapest(instancesByCost(formula, goal, "1 + b <= s + a * -1", "s + a * -1 <= c")));
    }

    /** Whether {@code s - 1 <= c} holds is open, but both branches are equal. */
    @Test
    void conditionBetweenEqualBranchesNeedNotBeDecided() {
        final String formula = "\\forall int x; p("
            + read("array",
                "x + (\\if (x <= c) \\then (1) \\else (\\if (x <= b) \\then (1) \\else (a)))")
            + ")";
        assertEquals(terms("s + -1"),
            cheapest(instancesByCost(formula, "p(" + read("array", "s") + ")", "s + -1 <= b")));
    }

    /**
     * The trigger {@code array[x + 1]} assumes the wrong branch. But the instance is useful for the
     * other branch, which has no trigger because {@code x} does not occur in it.
     */
    @Test
    void instanceForABranchWithoutTriggerIsCheapest() {
        final String formula = "\\forall int x; p("
            + read("array", "\\if (x <= c) \\then (x + 1) \\else (b)") + ")";
        assertEquals(terms("b + -1"),
            cheapest(instancesByCost(formula, "p(" + read("array", "b") + ")", "1 + c <= -1 + b")));
    }

    /** With {@code s - 1} the literal is the fact. */
    @Test
    void instanceWhoseLiteralHoldsIsNotOffered() {
        final String fact = "p(" + read("array", "s") + ")";
        assertEquals(terms("s + -1", "s + a * -1"), all(instancesByCost(ONE_READ, "p(t)", fact)));
        assertEquals(terms("s + a * -1"),
            all(instancesByCost(ONE_READ, "p(t)", fact, ELSE_BRANCH)));
    }

    /** With {@code s - 1} the first clause holds, but the second one is new. */
    @Test
    void instanceThatAnotherClauseNeedsIsOffered() {
        final String read = read("array", "x + 1");
        final String fact = "p(" + read("array", "s") + ")";
        assertEquals(terms(), all(instancesByCost("\\forall int x; (p(" + read + ") | x <= b)",
            "s <= b", fact)));
        assertEquals(terms("s + -1"),
            all(instancesByCost("\\forall int x; ((p(" + read + ") | x <= b) & x <= c)", "s <= b",
                fact)));
    }

    /**
     * The literal holds for {@code y = t}, but {@code x = s - 1} is also needed with {@code y = b}.
     */
    @Test
    void instanceWithASecondVariableIsOffered() {
        assertEquals(terms("s + -1"),
            all(instancesByCost(
                "\\forall int x; \\forall int y; (q(" + read("array", "x + 1")
                    + ", y) | x + y <= c)",
                "s <= b", "q(" + read("array", "s") + ", t)")));
    }

    /** {@code s - 1} assumes the wrong branch, but the instance can still be useful. */
    @Test
    void instanceForAnotherBranchIsOffered() {
        assertEquals(terms("s + -1", "s + a * -1"), all(
            instancesByCost(ONE_READ, "p(" + read("array", "s") + ")", "s + -1 <= c")));
    }

    /** The variable does not occur in the if-then-else term. So the solution can contain it. */
    @Test
    void solutionWithAnIfThenElseTermIsOffered() {
        final String offset = "(\\if (t <= c) \\then (a) \\else (1))";
        assertEquals(terms("s + " + offset + " * -1"),
            all(instancesByCost("\\forall int x; p(" + read("array", "x + " + offset) + ")",
                "p(" + read("array", "s") + ")")));
    }

    /** With {@code s - 1} each literal is equivalent to the goal, but written in another way. */
    @Test
    void literalsAreComparedUpToArithmeticAndEquations() {
        final String read = read("array", INDEX);
        assertLiteralCloses(read + " = " + read("other", "x + 3"),
            read("other", "s + 2") + " = " + read("array", "s"));
        assertLiteralCloses(read + " = x", "s = 1 + " + read("array", "s"));
        assertLiteralCloses("p(b + " + read + " + x)",
            "p(s + -1 + " + read("array", "s") + " + b)");
        assertLiteralCloses("q(" + read + ", t + 5)", "q(" + read("array", "s") + ", 7)", "t = 2");
        // the sum becomes b only after the equation t = a
        assertLiteralCloses("q(" + read + ", f(b + t + a * -1))",
            "q(" + read("array", "s") + ", 7)",
            "t = a", "f(b) = 7");
    }

    /** Asserts that {@code s - 1} is the cheapest instance of {@code x} in a literal. */
    private static void assertLiteralCloses(String literal, String goal, String... equations) {
        final List<String> facts = new ArrayList<>(List.of(equations));
        facts.add(ELSE_BRANCH);
        assertEquals(terms("s + -1"), cheapest(instancesByCost("\\forall int x; " + literal, goal,
            facts.toArray(String[]::new))), literal);
    }
}
