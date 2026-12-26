/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.control.instantiation_model;

import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.proof.BuiltInRuleAppIndex;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.TacletIndex;
import de.uka.ilkd.key.proof.TacletIndexKit;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.rule.NoFindTaclet;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.rule.tacletbuilder.NoFindTacletBuilder;
import de.uka.ilkd.key.rule.tacletbuilder.TacletGoalTemplate;

import org.key_project.logic.Name;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Regression test for parsing a program-schema-variable row of a find-less taclet application,
 * whose {@code posInOccurrence()} is {@code null}.
 */
class TacletFindModelNullPosTest {

    @Test
    void parseProgramSVRowsWithoutPosition() throws Exception {
        TacletForTests.parse();
        Services services = TacletForTests.services();

        Proof proof = new Proof("TacletFindModelNullPosTest", TacletForTests.initConfig());
        Sequent emptySequents = JavaDLSequentKit.getInstance().getEmptySequent();
        Node node = new Node(proof, emptySequents);
        TacletIndex tacletIndex = TacletIndexKit.getKit().createTacletIndex();
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        BuiltInRuleAppIndex builtInRuleAppIndex = new BuiltInRuleAppIndex(null);
        Goal goal = new Goal(node, tacletIndex, builtInRuleAppIndex, proof.getServices());

        ProgramSV labelSV = SchemaVariableFactory.createProgramSV(
            new ProgramElementName("#label"), ProgramSVSort.LABEL, false);
        JTerm modality = services.getTermBuilder().box(
            JavaBlock.createJavaBlock(new StatementBlock(labelSV)),
            services.getTermBuilder().tt());
        Sequent addedSequent = JavaDLSequentKit
                .createSuccSequent(ImmutableList.singleton(new SequentFormula(modality)));

        NoFindTacletBuilder builder = new NoFindTacletBuilder();
        builder.setName(new Name("taclet_with_label_goal_template"));
        builder.addTacletGoalTemplate(
            new TacletGoalTemplate(addedSequent, ImmutableList.nil()));
        NoFindTaclet taclet = builder.getNoFindTaclet();

        NoPosTacletApp app = NoPosTacletApp.createNoPosTacletApp(taclet);
        TacletFindModel model = new TacletFindModel(app, services,
            TacletForTests.getNamespaces(), TacletForTests.getAbbrevs(), goal);

        int row = -1;
        for (int i = 0; i < model.getRowCount(); i++) {
            if (model.getValueAt(i, 0) == labelSV) {
                row = i;
                break;
            }
        }
        assertTrue(row >= 0, "the program schema variable must have a row");

        model.setValueAt("testLabel", row, 1);
        TacletApp result = model.createTacletAppFromVarInsts();

        assertNotNull(result);
        assertEquals("testLabel",
            Objects.toString(result.instantiations().getInstantiation(labelSV)));
    }
}
