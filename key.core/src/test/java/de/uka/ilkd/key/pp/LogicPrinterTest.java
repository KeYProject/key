/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.pp;

import java.io.IOException;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.rule.FindTaclet;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.prover.sequent.Sequent;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

class LogicPrinterTest {

    /**
     * Tests that the pretty printer keeps the notation settings chosen by the caller. The
     * constructor used to refresh with the defaults, silently turning pretty syntax back on.
     */
    @Test
    void nonPrettyPrinterKeepsNotationSettings() {
        Services services = TacletForTests.services();
        NotationInfo notation = new NotationInfo();
        notation.refresh(services, false, false, false);
        LogicPrinter lp = LogicPrinter.purePrinter(notation, services);
        assertFalse(lp.getNotationInfo().isPrettySyntax(),
            "pretty syntax must stay disabled");
    }

    /**
     * Tests that no stackoverflow exception is thrown when pretty printing a taclet
     * containing a modality.
     */
    @Test
    void printModalityTerm() {
        NamespaceSet nss = new NamespaceSet();
        Services services = TacletForTests.services();// new
                                                      // Services(AbstractProfile.getDefaultProfile());
        KeyIO io = new KeyIO(services, services.getNamespaces());
        FindTaclet taclet = null;
        try {
            taclet = (FindTaclet) Objects.requireNonNull(io
                    .load(
                        """
                                \\rules { test {
                                   \\schemaVar \\modalOperator {diamond, box, diamond_transaction, box_transaction} #allmodal;
                                   \\find(\\modality{#allmodal} {}\\endmodality(true))
                                   \\replacewith(\\modality{#allmodal} {}\\endmodality(true))
                                };}
                                """)
                    .loadComplete().get(0),
                "taclet is present in the test source");
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
        LogicPrinter lp = LogicPrinter.purePrinter(new NotationInfo(), services);
        lp.printTaclet(taclet, SVInstantiations.EMPTY_SVINSTANTIATIONS, true, false);
        SVInstantiations inst = SVInstantiations.EMPTY_SVINSTANTIATIONS.add(
            ((JModality) taclet.find().op()).kind(),
            JModality.JavaModalityKind.DIA, services);
        lp.printTaclet(taclet, inst, true, false);
        assertTrue(true);
    }

    @Test
    void printAnonUpdateTerm1() {
        Services services = TacletForTests.services().copy(false);
        KeyIO io = new KeyIO(services, services.getNamespaces());
        JTerm problem = null;
        try {
            KeyIO.Loader loader = io
                    .load(
                        """
                                 \\functions {
                                    Heap h1;
                                    Heap h2;
                                    Heap h3;
                                    Field fld;
                                 }

                                 \\programVariables { Object o; }

                                 \\problem {
                                      anon(store(h1, o, fld, null), union<Loc>(union<Loc>(allFields(o), singleton<Loc>(pair<Object, Field>(o,fld))), allObjects(fld)), h2) = h3
                                 }
                                """);
            Sequent seq = Objects.requireNonNull(loader.loadCompleteProblem().getProblem(),
                "problem is present in the test source");
            problem = (JTerm) seq.succedent().getFirst().formula();
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
        try {
            LogicPrinter.quickPrintTerm(problem, services);
        } catch (Exception e) {
            throw new AssertionError("pretty printing failed", e);
        }
        assertTrue(true);
    }


}
