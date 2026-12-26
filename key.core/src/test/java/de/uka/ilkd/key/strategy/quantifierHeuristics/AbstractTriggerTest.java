/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Arrays;
import java.util.HashSet;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.sort.ArraySort;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.IntegerSums;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableSet;

import static org.junit.jupiter.api.Assertions.assertEquals;

/** Declares symbols for formulas and checks the instances that the triggers of a formula find. */
abstract class AbstractTriggerTest {
    static final Services services = HelperClassForTests.createServices();

    static {
        final Sort integer = services.getTypeConverter().getIntegerLDT().targetSort();
        final Sort bool = JavaDLTheory.FORMULA;
        for (final String constant : new String[] { "a", "b", "c", "s", "t" }) {
            declare(constant, integer);
        }
        for (int i = 1; i <= 40; i++) {
            declare("k" + i, integer);
            declare("c" + i, bool);
        }
        declare("h",
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT")
                    .targetSort());
        final Sort array = ArraySort.getArraySort(integer, services.getJavaInfo().objectSort(),
            services.getJavaInfo().cloneableSort(), services.getJavaInfo().serializableSort());
        declare("array", array);
        declare("other", array);
        declare("f", integer, integer);
        declare("p", bool, integer);
        declare("q", bool, integer, integer);
        declare("r", bool, integer, integer, integer);
    }

    private static void declare(String name, Sort sort, Sort... arguments) {
        services.getNamespaces().functions().add(new JFunction(new Name(name), sort, arguments));
    }

    static JTerm parse(String term) {
        return new KeyIO(services, services.getNamespaces()).parseExpression(term);
    }

    static String ifThenElse(String condition, String thenTerm, String elseTerm) {
        return "(\\if (" + condition + ") \\then (" + thenTerm + ") \\else (" + elseTerm + "))";
    }

    static Term normalForm(Term sum) {
        return IntegerSums.normalize((JTerm) sum, services);
    }

    static Set<Term> terms(String... terms) {
        return Arrays.stream(terms).map(t -> normalForm(parse(t))).collect(Collectors.toSet());
    }

    /** Asserts which instances of the first variable the triggers find in a term of the sequent. */
    static void assertInstances(String formula, String target, String... expected) {
        final JTerm all = parse(formula);
        final Set<Term> instances = new HashSet<>();
        for (final Trigger trigger : TriggersSet.create(all, services).getAllTriggers()) {
            for (final Substitution match : trigger.getSubstitutionsFromTerms(
                DefaultImmutableSet.<Term>nil().add(parse(target)), services)) {
                instances.add(normalForm(Objects.requireNonNull(
                    match.getSubstitutedTerm(all.varsBoundHere(0).get(0)), "instance")));
            }
        }
        assertEquals(terms(expected), instances, target);
    }
}
