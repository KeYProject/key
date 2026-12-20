/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.theory;

import java.util.List;
import java.util.stream.Stream;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning.LiteralDecision;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.sort.Sort;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the keys of literals and axioms, see {@link TheoryReasoning#getAxiomKey}.
 */
public class TheoryReasoningTest {

    @Test
    void axiomWithAnotherKeyDecidesNothing() {
        final Services services = HelperClassForTests.createServices();
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        for (final String constant : List.of("c", "d")) {
            services.getNamespaces().functions().add(new JFunction(new Name(constant), intSort));
        }
        services.getNamespaces().functions()
                .add(new JFunction(new Name("p"), JavaDLTheory.FORMULA, intSort));
        final List<JTerm> literals = Stream.of("c <= -1", "c < 0", "!c >= 0", "0 <= c", "d >= c",
            "!d < c", "c - d > 3", "2 * c <= 3", "!2 * c > 7", "c + d > 0", "-5 >= d + c",
            "c * d <= 1", "!d * c < 2", "c = d", "!c = d", "p(c)", "!p(c)", "\\forall int x; p(x)",
            "\\forall int y; p(y)", "!(\\forall int z; p(z))")
                .map(new KeyIO(services)::parseExpression)
                .toList();
        int decided = 0;
        for (final TheoryReasoning support : services.getProfile().getTheorySupports(false)) {
            for (final JTerm literal : literals) {
                final long key = support.getAxiomKey(literal, services);
                for (final JTerm axiom : literals) {
                    final LiteralDecision decision =
                        support.decideFromAxiom(literal, axiom, services);
                    if (key == TheoryReasoning.NO_KEY
                            || key != support.getAxiomKey(axiom, services)) {
                        assertEquals(LiteralDecision.UNKNOWN, decision,
                            support.getClass() + ": " + literal + " from " + axiom);
                    } else if (decision != LiteralDecision.UNKNOWN) {
                        decided++;
                    }
                }
            }
        }
        assertTrue(decided > 0);
    }
}
