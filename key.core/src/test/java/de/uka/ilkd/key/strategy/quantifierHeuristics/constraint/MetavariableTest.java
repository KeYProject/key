/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.constraint;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.logic.sort.SortImpl;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.strategy.quantifierHeuristics.ReplacerOfQuanVariablesWithMetavariables;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the equality and the order of metavariables.
 */
public class MetavariableTest {

    private final Sort sort = new SortImpl(new Name("S"));
    private final Services services = TacletForTests.services();
    private final TermBuilder tb = services.getTermBuilder();

    private Metavariable inTrigger(String name) {
        return new Metavariable(new Name(name), sort);
    }

    private Metavariable inTarget(String name) {
        return new Metavariable(new Name(name), sort, true);
    }

    @Test
    void nameSortAndSideDecideEquality() {
        assertEquals(inTrigger("x"), inTrigger("x"));
        assertEquals(inTrigger("x").hashCode(), inTrigger("x").hashCode());
        assertNotEquals(inTrigger("x"), inTrigger("y"));
        assertNotEquals(inTrigger("x"), inTarget("x"));
        assertNotEquals(inTrigger("x"),
            new Metavariable(new Name("x"), new SortImpl(new Name("T"))));
    }

    @Test
    void orderDoesNotDependOnCreation() {
        final Metavariable target = inTarget("x");
        final Metavariable trigger = inTrigger("x");
        assertTrue(trigger.compareTo(target) < 0);
        assertTrue(trigger.compareTo(inTarget("x")) < 0);
        assertTrue(target.compareTo(trigger) > 0);
        assertTrue(inTarget("a").compareTo(inTrigger("b")) < 0);
        assertEquals(0, trigger.compareTo(inTrigger("x")));
    }

    /** The variables of a trigger and of its target can have the same name. */
    @Test
    @SuppressWarnings("deprecation") // Constraint is deprecated without a replacement
    void sameNameInTriggerAndTargetIsNoCycle() {
        final Function f = new JFunction(new Name("f"), sort, sort);
        assertTrue(Constraint.BOTTOM
                .unify(tb.func(f, tb.var(inTarget("x"))), tb.var(inTrigger("x")), services)
                .isSatisfiable());
    }

    /** Each trigger is unified with the same term, not with a copy of its own. */
    @Test
    void targetIsNotCopiedForEachTrigger() {
        final Function p = new JFunction(new Name("p"), JavaDLTheory.FORMULA, sort);
        final LogicVariable x = new LogicVariable(new Name("x"), sort);
        final JTerm formula = tb.all(x, tb.func(p, tb.var(x)));
        assertSame(withMetavariables(formula), withMetavariables(formula));
    }

    private Term withMetavariables(JTerm formula) {
        return ReplacerOfQuanVariablesWithMetavariables
                .createSubstitutionForVars(formula, true, services)
                .apply(formula.sub(0), services);
    }
}
