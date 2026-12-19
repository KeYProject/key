/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Arrays;
import java.util.HashSet;
import java.util.Set;
import java.util.function.IntFunction;
import java.util.stream.Collectors;
import java.util.stream.IntStream;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.sort.ArraySort;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/** Tests the instances that triggers of formulas with if-then-else terms find. */
class IfThenElseExpansionTest {
    private static Services services;

    @BeforeAll
    static void declareSymbols() {
        services = HelperClassForTests.createServices();
        final Sort integer = services.getTypeConverter().getIntegerLDT().targetSort();
        final Sort bool = JavaDLTheory.FORMULA;
        for (final String constant : new String[] { "a", "b" }) {
            declare(constant, integer);
        }
        for (int i = 1; i <= 40; i++) {
            declare("k" + i, integer);
            declare("c" + i, bool);
        }
        declare("h", services.getTypeConverter().getHeapLDT().targetSort());
        declare("array", ArraySort.getArraySort(integer, services.getJavaInfo().objectSort(),
            services.getJavaInfo().cloneableSort(), services.getJavaInfo().serializableSort()));
        declare("f", integer, integer);
        declare("p", bool, integer);
        declare("q", bool, integer, integer);
        declare("r", bool, integer, integer, integer);
    }

    private static void declare(String name, Sort sort, Sort... arguments) {
        services.getNamespaces().functions()
                .add(new JFunction(new Name(name), sort, arguments));
    }

    private static JTerm parse(String term) {
        return new KeyIO(services, services.getNamespaces()).parseExpression(term);
    }

    private static String ifThenElse(String condition, String thenTerm, String elseTerm) {
        return "(\\if (" + condition + ") \\then (" + thenTerm + ") \\else (" + elseTerm + "))";
    }

    private static ImmutableSet<Trigger> triggers(JTerm formula) {
        return TriggersSet.create(formula, services).getAllTriggers();
    }

    /** Asserts which instances of the first variable the triggers find in a term of the sequent. */
    private static void assertInstances(String formula, String target, String... expected) {
        final JTerm all = parse(formula);
        final Set<Term> instances = new HashSet<>();
        for (final Trigger trigger : triggers(all)) {
            for (final Substitution match : trigger.getSubstitutionsFromTerms(
                DefaultImmutableSet.<Term>nil().add(parse(target)), services)) {
                instances.add(match.getSubstitutedTerm(all.varsBoundHere(0).get(0)));
            }
        }
        assertEquals(Arrays.stream(expected).map(IfThenElseExpansionTest::parse)
                .collect(Collectors.toSet()),
            instances, target);
    }

    @Test
    void variableIsReadFromABranch() {
        final String formula = "\\forall int x; p(" + ifThenElse("c1", "x", "0") + ")";
        assertInstances(formula, "p(a)", "a");
        final String nested = ifThenElse("c1", "0", ifThenElse("c2", "x", "1"));
        assertInstances("\\forall int x; p(" + nested + ")", "p(a)", "a");
    }

    @Test
    void otherIfThenElseTermsMatchEachOfTheirBranches() {
        final String formula = "\\forall int x; r(" + ifThenElse("c1", "x", "0") + ", "
            + ifThenElse("c2", "1", ifThenElse("c3", "2", "3")) + ", "
            + ifThenElse("c4", "f(4)", "f(5)") + ")";
        for (final String second : new String[] { "1", "2", "3" }) {
            for (final String third : new String[] { "f(4)", "f(5)" }) {
                assertInstances(formula, "r(a, " + second + ", " + third + ")", "a");
            }
        }
        assertInstances(formula, "r(a, 4, f(4))");
        // an if-then-else term with an undecided condition
        assertInstances(formula, "r(a, " + ifThenElse("c2", "1", "2") + ", f(4))", "a");
    }

    @Test
    void allBranchesMatchWithTheSameInstance() {
        final String formula = "\\forall int x; q(" + ifThenElse("c1", "x", "0") + ", "
            + ifThenElse("c2", "x", "1") + ")";
        assertInstances(formula, "q(a, a)", "a");
        assertInstances(formula, "q(a, 1)", "a");
        assertInstances(formula, "q(a, b)");
    }

    @Test
    void partOfTheLiteralIsATrigger() {
        // f(x) is found in the branch, although x also occurs outside of the if-then-else term
        final String formula =
            "\\forall int x; q(f(" + ifThenElse("c1", "x", "0") + "), x + 1)";
        assertInstances(formula, "q(f(a), b)", "a");
    }

    @Test
    void twoVariablesAreReadFromDifferentBranches() {
        final String formula = "\\forall int x; \\forall int y; q("
            + ifThenElse("x < k1", "x", ifThenElse("x < k2", "x + 1", "0")) + ", "
            + ifThenElse("y < k3", "0", ifThenElse("y < k4", "y", "1")) + ")";
        assertInstances(formula, "q(a, b)", "a", "-1 + a");
    }

    @Test
    void sumsMatchInNormalForm() {
        // 3 + (-2 + a) is 1 + a
        final String formula = "\\forall int x; q(" + ifThenElse("c1", "3 + x", "0") + ", x)";
        assertInstances(formula, "q(1 + a, -2 + a)", "-2 + a");
        assertInstances(formula, "q(2 + a, -2 + a)");
    }

    @Test
    void sumIsSolvedWithEachBranch() {
        final String formula = "\\forall int x; p(select<int>(h, array, arr(x + "
            + ifThenElse("x < k1", "1", "0") + ")))";
        assertInstances(formula, "p(select<int>(h, array, arr(a)))", "a", "-1 + a");
    }

    @Test
    void ifThenElseTermWithoutVariablesIsPartOfTheSolution() {
        final String value = ifThenElse("c1", "1", "0");
        assertInstances(
            "\\forall int x; p(select<int>(h, array, arr(x + " + value + ")))",
            "p(select<int>(h, array, arr(a)))", "a + " + value + " * -1");
    }

    @Test
    void termsOfQuantifiedFormulasMatch() {
        final String formula = "\\forall int x; r(" + ifThenElse("c1", "x", "0") + ", "
            + ifThenElse("c2", "1", "2") + ", " + ifThenElse("c3", "f(4)", "f(5)") + ")";
        assertInstances(formula, "\\forall int y; (q(y, b) | r(a, 2, f(y)))", "a");
        assertInstances(formula, "\\forall int y; (q(y, b) | r(a, 3, f(y)))");
    }

    @Test
    void branchThatIsATriggerDoesNotMatchInAQuantifiedFormula() {
        // The second if-then-else term of the formula matches the first one with a for x, and its
        // else-branch f(x) matches f(x). But f(x) is a trigger, and f(a) does not occur.
        final String formula = "\\forall int x; q(" + ifThenElse("x <= k1", "x", "f(x)") + ", "
            + ifThenElse("x <= k1", "a", ifThenElse("x = k2", "1", "f(x)")) + ")";
        assertInstances(formula, formula);
    }

    @Test
    void variableIsBoundToATermOfAQuantifiedFormula() {
        // x <= k1 ? ... : x matches x <= k1 ? x : a
        final String inner = ifThenElse("x = k2", ifThenElse("x <= k1", "x", "a"), "f(x)");
        final String formula = "\\forall int x; p(" + ifThenElse("x <= k1", inner, "x") + ")";
        assertInstances(formula, formula, "a");
    }

    private static int numberOfTriggers(IntFunction<String> formula, int size) {
        return triggers(parse(formula.apply(size))).size();
    }

    /** Asserts that the number of triggers grows linearly with the size of a formula. */
    private static void assertLinearNumberOfTriggers(IntFunction<String> formula) {
        final int increase = numberOfTriggers(formula, 20) - numberOfTriggers(formula, 10);
        assertEquals(2 * increase,
            numberOfTriggers(formula, 40) - numberOfTriggers(formula, 20));
    }

    @Test
    void numberOfTriggersIsLinearInTheNumberOfIfThenElseTerms() {
        // All combinations of kept and replaced terms would yield 2^(n+1)-1 expansions.
        assertLinearNumberOfTriggers(n -> {
            String term = "0";
            for (int i = 1; i <= n; i++) {
                term = ifThenElse("c" + i, "k" + i, term);
            }
            return "\\forall int x; q(" + term + ", x)";
        });
        assertLinearNumberOfTriggers(n -> {
            String term = "0";
            for (int i = 1; i <= n; i++) {
                term = ifThenElse("x = k" + i, "f(" + i + ")", term);
            }
            return "\\forall int x; p(" + term + ")";
        });
    }

    @Test
    void equalSumsAreBuiltOnce() {
        // The sum has n+1 values. There are 2^n combinations of branches.
        assertLinearNumberOfTriggers(n -> "\\forall int x; \\forall int y; q(x + "
            + IntStream.rangeClosed(1, n).mapToObj(i -> ifThenElse("x < k" + i, "1", "0"))
                    .collect(Collectors.joining(" + "))
            + ", y)");
    }
}
