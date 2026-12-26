/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.constraint;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.sort.SortImpl;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the instantiations of metavariables computed by {@link EqualityConstraint}.
 */
@SuppressWarnings({ "deprecation", "initialization.field.uninitialized" }) // Constraint is
// deprecated without a replacement
public class EqualityConstraintTest {

    private final Sort sort = new SortImpl(new Name("S"));
    private final Function f = new JFunction(new Name("f"), sort, sort);
    private final Metavariable x = new Metavariable(new Name("x"), sort);
    private final Metavariable y = new Metavariable(new Name("y"), sort);
    private final Metavariable z = new Metavariable(new Name("z"), sort);

    private Services services;
    private TermBuilder tb;
    private JTerm a;

    @BeforeEach
    void setUp() {
        services = TacletForTests.services();
        tb = services.getTermBuilder();
        a = tb.func(new JFunction(new Name("a"), sort));
    }

    private JTerm f(JTerm argument) {
        return tb.func(f, argument);
    }

    /** Returns the constraint for equations given as pairs of sides. */
    private Constraint unify(JTerm... sides) {
        Constraint constraint = Constraint.BOTTOM;
        for (int i = 0; i < sides.length; i += 2) {
            constraint = constraint.unify(sides[i], sides[i + 1], services);
        }
        return constraint;
    }

    @Test
    void metavariableBoundToAnotherMetavariable() {
        // y -> x, x -> a
        final Constraint c = unify(tb.var(y), tb.var(x), tb.var(x), a);
        assertEquals(a, c.getInstantiation(x, services));
        assertEquals(a, c.getInstantiation(y, services));
    }

    @Test
    void metavariablesInsideAnInstantiation() {
        // x -> f(y), y -> f(z), z -> a
        final Constraint c = unify(tb.var(x), f(tb.var(y)), tb.var(y), f(tb.var(z)), tb.var(z), a);
        assertEquals(f(f(a)), c.getInstantiation(x, services));
        assertEquals(f(a), c.getInstantiation(y, services));
    }

    @Test
    void metavariablesWithoutInstantiationRemain() {
        // x -> f(y), y -> f(z)
        final Constraint c = unify(tb.var(x), f(tb.var(y)), tb.var(y), f(tb.var(z)));
        assertEquals(tb.var(z), c.getInstantiation(z, services));
        assertEquals(f(f(tb.var(z))), c.getInstantiation(x, services));
    }

    @Test
    void cyclicEquationsAreNotSatisfiable() {
        // x -> f(y), y -> f(z), z -> f(x)
        final Constraint c = unify(tb.var(x), f(tb.var(y)), tb.var(y), f(tb.var(z)));
        assertTrue(c.isSatisfiable());
        assertFalse(c.unify(tb.var(z), f(tb.var(x)), services).isSatisfiable());
        // The cycle check reads the instantiations computed before.
        c.getInstantiation(x, services);
        assertFalse(c.unify(tb.var(z), f(tb.var(x)), services).isSatisfiable());
    }
}
