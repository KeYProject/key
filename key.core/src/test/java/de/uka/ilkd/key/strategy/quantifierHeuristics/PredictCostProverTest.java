/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.TermFactory;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableMap;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableMap;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;

/**
 * Tests for the cost the quantifier heuristic assigns to a candidate instantiation
 * ({@link PredictCostProver#computerInstanceCost}). A cost of {@code -1} means the instantiated
 * formula is trivially true under the assumptions, so the instantiation is useless and is
 * dropped by the callers.
 *
 * <p>
 * The formula modelled here is an array range invariant of the shape occurring in removeDup:
 * {@code x <= -1 | x >= n | p(x)} (index out of range below, out of range above, or the element
 * property holds). Instantiating it with an index known to be out of range makes a range
 * disjunct true, so the instance is useless and its cost must be {@code -1}.
 */
// The fixtures are assigned in @BeforeEach; the Initialization Checker cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class PredictCostProverTest {

    private Services services;
    private TermBuilder tb;
    private LogicVariable x; // the quantified index
    private JTerm c; // the concrete index to instantiate with (a skolem like j_3)
    private JTerm n; // the upper range bound
    private Function p; // the element property p(int) : Formula

    @BeforeEach
    public void setUp() {
        services = TacletForTests.services();
        tb = services.getTermBuilder();
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        x = new LogicVariable(new Name("x"), intSort);
        c = tb.func(new JFunction(new Name("c_idx"), intSort));
        n = tb.func(new JFunction(new Name("n_bound"), intSort));
        p = new JFunction(new Name("p_prop"), JavaDLTheory.FORMULA, intSort);
    }

    /** The invariant body {@code x <= -1 | x >= n | p(x)}. */
    private JTerm matrix() {
        return tb.or(tb.leq(tb.var(x), tb.zTerm(-1)),
            tb.or(tb.geq(tb.var(x), n), tb.func(p, tb.var(x))));
    }

    /** The substitution {@code x := c}. */
    private Substitution instantiateWithC() {
        ImmutableMap<QuantifiableVariable, Term> map = DefaultImmutableMap.nilMap();
        map = map.put(x, c);
        return new Substitution(map);
    }

    private ImmutableSet<JTerm> assumptions(JTerm... literals) {
        ImmutableSet<JTerm> set = DefaultImmutableSet.nil();
        for (JTerm literal : literals) {
            set = set.add(literal);
        }
        return set;
    }

    private long cost(ImmutableSet<JTerm> assumptions) {
        return cost(matrix(), assumptions);
    }

    private long cost(JTerm matrix, ImmutableSet<JTerm> assumptions) {
        return PredictCostProver.computerInstanceCost(instantiateWithC(), matrix, assumptions,
            services);
    }

    @Test
    public void uselessWhenLowerBoundKnownDirectly() {
        // c <= -1 is assumed, so the first disjunct is true and the instance is useless
        assertEquals(-1, cost(assumptions(tb.leq(c, tb.zTerm(-1)))));
    }

    @Test
    public void uselessWhenStrongerLowerBoundKnown() {
        // c <= -2 entails c <= -1, so the first disjunct is still provably true
        assertEquals(-1, cost(assumptions(tb.leq(c, tb.zTerm(-2)))));
    }

    @Test
    public void uselessWhenUpperBoundKnown() {
        // c >= n is assumed, so the second disjunct is true
        assertEquals(-1, cost(assumptions(tb.geq(c, n))));
    }

    @Test
    public void usefulWhenIndexInRange() {
        // 0 <= c < n leaves only p(c): the instance is not trivially true
        assertNotEquals(-1, cost(assumptions(tb.geq(c, tb.zero()), tb.lt(c, n))));
    }

    @Test
    public void singleLiteralDecidesOtherClauses() {
        // The right clause is refined first. Its only literal c <= -1 refutes c >= 0, so only
        // p(c) remains of the left clause.
        final JTerm clauses =
            tb.and(tb.or(tb.geq(tb.var(x), tb.zero()), tb.func(p, tb.var(x))),
                tb.leq(tb.var(x), tb.zTerm(-1)));
        assertEquals(1, cost(clauses, assumptions()));
    }

    @Test
    public void firstAxiomDecides() {
        // The two axioms contradict each other. The first one proves the literal c <= 5 by
        // arithmetic, the second one refutes it by equality. The last added axiom comes first.
        final JTerm literal = tb.leq(tb.var(x), tb.zTerm(5));
        final JTerm proves = tb.leq(c, tb.zTerm(3));
        final JTerm refutes = tb.not(tb.leq(c, tb.zTerm(5)));
        assertEquals(-1, cost(literal, assumptions(refutes, proves)));
        assertEquals(0, cost(literal, assumptions(proves, refutes)));
    }

    @Test
    public void constantsAreDecidedBeforeTheAxioms() {
        final TermFactory tf = services.getTermFactory();
        final JTerm element = tb.func(p, tb.var(x));
        final JTerm notTrue = tf.createTerm(Junctor.NOT, tb.tt());
        assertEquals(0, cost(tf.createTerm(Junctor.AND, element, notTrue), assumptions()));
        // The axiom false equals the literal false, but does not make it true.
        assertEquals(1,
            cost(tf.createTerm(Junctor.OR, tb.ff(), element), assumptions(tb.ff())));
    }

    @Test
    public void usefulWhenNothingKnown() {
        // without any range assumption the element property remains, so not useless
        assertNotEquals(-1, cost(assumptions()));
    }
}
