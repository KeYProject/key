/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic;

import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.logic.sort.SortImpl;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.logic.Name;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.PIOPathIterator;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;


// Set up per test in setUp(); the Initialization Checker cannot see the JUnit lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class TestPosInOcc {

    // assigned in setUp() before every test; JUnit lifecycle initialization is invisible
    // to NullAway's field initialization analysis
    @SuppressWarnings("NullAway")
    private static TermBuilder TB;

    @BeforeEach
    public void setUp() {
        TB = TacletForTests.services().getTermBuilder();
    }

    @Test
    public void testIterator() {
        Sort sort1 = new SortImpl(new Name("S1"));
        LogicVariable x = new LogicVariable(new Name("x"), sort1);
        Function f = new JFunction(new Name("f"), sort1, sort1);
        Function p = new JFunction(new Name("p"), JavaDLTheory.FORMULA, sort1);


        JTerm[] terms = new JTerm[3];
        terms[0] = TB.var(x);
        terms[1] = TB.func(f, new JTerm[] { terms[0] });
        terms[2] = TB.func(p, new JTerm[] { terms[1] });

        PosInOccurrence pio =
            new PosInOccurrence(new SequentFormula(terms[2]), PosInTerm.getTopLevel(), true);

        PIOPathIterator it = pio.iterator();

        // a top-level position

        assertTrue(it.hasNext());
        assertTrue(it.next() == -1 && it.getSubTerm() == terms[2]
                && it.getPosInOccurrence().subTerm() == terms[2] && it.getChild() == -1);

        // two nodes deeper

        pio = pio.down(0).down(0);
        it = pio.iterator();

        assertTrue(it.hasNext());
        assertTrue(it.next() == 0 && it.getSubTerm() == terms[2]
                && it.getPosInOccurrence().subTerm() == terms[2] && it.getChild() == 0);

        assertTrue(it.hasNext());
        assertTrue(it.next() == 0 && it.getSubTerm() == terms[1]
                && it.getPosInOccurrence().subTerm() == terms[1] && it.getChild() == 0);

        assertTrue(it.hasNext());
        assertTrue(it.next() == -1 && it.getSubTerm() == terms[0]
                && it.getPosInOccurrence().subTerm() == terms[0] && it.getChild() == -1);

        assertFalse(it.hasNext());
    }


    @Test
    public void testReplaceConstrainedFormula() {
        Sort sort1 = new SortImpl(new Name("S1"));
        LogicVariable x = new LogicVariable(new Name("x"), sort1);
        Function c = new JFunction(new Name("c"), sort1, new Sort[] {});
        Function f = new JFunction(new Name("f"), sort1, sort1);
        Function p = new JFunction(new Name("p"), JavaDLTheory.FORMULA, sort1);

        JTerm[] terms = new JTerm[3];
        terms[0] = TB.var(x);
        terms[1] = TB.func(f, new JTerm[] { terms[0] });
        terms[2] = TB.func(p, new JTerm[] { terms[1] });
        SequentFormula cfma = new SequentFormula(terms[2]);

        JTerm[] terms2 = new JTerm[4];
        terms2[0] = TB.func(c);
        terms2[1] = TB.func(f, new JTerm[] { terms2[0] });
        terms2[2] = TB.func(f, new JTerm[] { terms2[1] });
        terms2[3] = TB.func(p, new JTerm[] { terms2[2] });
        SequentFormula cfma2 = new SequentFormula(terms2[3]);

        final PosInOccurrence topPIO =
            new PosInOccurrence(cfma, PosInTerm.getTopLevel(), true);


        // Test without metavariables involved
        PosInOccurrence pio = topPIO.down(0);
        assertSame(pio.subTerm(), terms[1]);
        PosInOccurrence pio2 = pio.replaceSequentFormula(cfma);
        assertEquals(pio, pio2);
        pio = pio.replaceSequentFormula(cfma2);
        assertSame(pio.subTerm(), terms2[2]);
    }

    /**
     * A {@link PosInOccurrence} must render itself in a human-readable way, naming the position and
     * the formula it points at. Regression guard against the default {@code Object} representation
     * ({@code PosInOccurrence@<hash>}) leaking into user-facing messages (e.g. proof-replay
     * errors).
     */
    @Test
    public void testToStringIsReadable() {
        Sort sort1 = new SortImpl(new Name("S1"));
        LogicVariable x = new LogicVariable(new Name("x"), sort1);
        Function f = new JFunction(new Name("f"), sort1, sort1);
        Function p = new JFunction(new Name("p"), JavaDLTheory.FORMULA, sort1);

        JTerm fml = TB.func(p, new JTerm[] { TB.func(f, new JTerm[] { TB.var(x) }) });

        String antec =
            new PosInOccurrence(new SequentFormula(fml), PosInTerm.getTopLevel(), true).toString();
        assertFalse(antec.contains("PosInOccurrence@"),
            "toString must not fall back to the default Object representation, but was: " + antec);
        assertTrue(antec.contains(fml.toString()),
            "toString should mention the formula, but was: " + antec);
        assertTrue(antec.contains("antecedent"), antec);

        String succ =
            new PosInOccurrence(new SequentFormula(fml), PosInTerm.getTopLevel(), false).toString();
        assertTrue(succ.contains("succedent"), succ);
    }
}
