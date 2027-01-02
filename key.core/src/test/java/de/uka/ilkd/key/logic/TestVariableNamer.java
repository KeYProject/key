/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic;

import java.util.Collections;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.UnaryAssignment;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.logic.sort.SortImpl;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.rule.AntecTaclet;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.tacletbuilder.AntecTacletBuilder;

import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Test;

import static de.uka.ilkd.key.java.ast.expression.UnaryAssignment.UnaryAssignmentKind.POST_INCREMENT;
import static org.junit.jupiter.api.Assertions.*;


// The final fields are built by helper methods in their initializers; the Initialization
// Checker cannot model that the helpers only read already-initialized state.
@SuppressWarnings("initialization.method.invocation.invalid")
public class TestVariableNamer {


    private final Proof proof = new Proof("TestVariableNamer",
        new InitConfig(new Services(AbstractProfile.getDefaultProfile())));
    private final Services services = proof.getServices();
    private final LocationVariable x = constructProgramVariable("x");
    private final LocationVariable xx = constructProgramVariable("x");
    private final LocationVariable y = constructProgramVariable("y");
    private final LocationVariable x_1 = constructProgramVariable("x_1");
    private final LocationVariable x_2 = constructProgramVariable("x_2");
    private final LocationVariable var_1 = constructProgramVariable("var_1");
    private final LocationVariable var_2 = constructProgramVariable("var_2");
    private final SequentFormula formulaWithX = constructFormula(x);
    private final SequentFormula formulaWithX_1 = constructFormula(x_1);
    private final SequentFormula formulaWithVar_1 = constructFormula(var_1);
    private final SchemaVariable variableSV = SchemaVariableFactory
            .createProgramSV(new ProgramElementName("sv"), ProgramSVSort.VARIABLE, false);


    private LocationVariable constructProgramVariable(ProgramElementName name) {
        KeYJavaType myKeyJavaType = new KeYJavaType(new SortImpl(new Name("mysort")));
        return new LocationVariable(name, new TypeRef(myKeyJavaType));
    }

    private LocationVariable constructProgramVariable(String name) {
        ProgramElementName pen = VariableNamer.parseName(name);
        assertEquals(pen.toString(), name);
        return constructProgramVariable(pen);
    }

    private SequentFormula constructFormula(ProgramVariable containedVar) {
        Statement statement = new UnaryAssignment(POST_INCREMENT, containedVar);
        StatementBlock statementBlock = new StatementBlock(statement);
        JavaBlock javaBlock = JavaBlock.createJavaBlock(statementBlock);

        JTerm term = services.getTermBuilder().dia(javaBlock, services.getTermBuilder().tt());

        return new SequentFormula(term);
    }


    private PosInOccurrence constructPIO(SequentFormula formula) {
        return new PosInOccurrence(formula, PosInTerm.getTopLevel(), true);
    }


    private Goal constructGoal(SequentFormula containedFormula) {
        final var empty = ImmutableList.<SequentFormula>nil();
        final var ante = ImmutableList.singleton(containedFormula);

        Sequent seq = JavaDLSequentKit.createSequent(ante, empty);
        Node node = new Node(proof, seq);

        TacletIndex tacletIndex = TacletIndexKit.getKit().createTacletIndex();
        BuiltInRuleAppIndex builtInRuleAppIndex = new BuiltInRuleAppIndex(new BuiltInRuleIndex());
        return new Goal(node, tacletIndex, builtInRuleAppIndex, proof.getServices());
    }


    private void addGlobal(Goal goal, ProgramVariable var) {
        goal.getLocalNamespaces().programVariables().addSafely(var);
        goal.node().addLocalProgVars(Collections.singletonList(var));
    }


    private boolean inGlobals(Goal goal, ProgramVariable globalVar) {
        return goal.node().getLocalProgVars().contains(globalVar);
    }

    private void addTacletApp(Goal goal, ProgramVariable containedVar) {
        JTerm findTerm = services.getTermBuilder().tt();
        AntecTacletBuilder builder = new AntecTacletBuilder();
        builder.setFind(findTerm);
        AntecTaclet taclet = builder.getAntecTaclet();
        NoPosTacletApp app = NoPosTacletApp.createNoPosTacletApp(taclet);

        SchemaVariable sv = SchemaVariableFactory.createProgramSV(new ProgramElementName("sv"),
            ProgramSVSort.STATEMENT, false);
        Statement statement = new UnaryAssignment(POST_INCREMENT, containedVar);
        app = (NoPosTacletApp) app.addCheckedInstantiation(sv, statement,
            goal.proof().getServices(), false);

        goal.ruleAppIndex().tacletIndex()
                .add(Objects.requireNonNull(app, "the checked instantiation must succeed"));
    }


    private boolean inTacletApps(Goal goal, ProgramVariable containedVar) {
        RuleAppIndex ruleAppIndex = goal.ruleAppIndex();
        TacletIndex tacletIndex = ruleAppIndex.tacletIndex();
        var noPosTacletApps = tacletIndex.getPartialInstantiatedApps();

        for (NoPosTacletApp noPosTacletApp : noPosTacletApps) {
            SVInstantiations insts = noPosTacletApp.instantiations();
            for (var e : insts.getInstantiationMap()) {
                Object inst = e.value().getInstantiation();
                if (inst instanceof UnaryAssignment uo
                        && uo.getKind() == POST_INCREMENT
                        && uo.getFirstElement() == containedVar) {
                    return true;
                }
            }
        }

        return false;
    }


    private void testTemporaryNames(VariableNamer vn) {
        ProgramElementName name = vn.getTemporaryNameProposal("x");
        assertNotEquals("x", name.getProgramName());

        LocationVariable v = constructProgramVariable(name);
        SequentFormula formula = constructFormula(v);
        Goal goal = constructGoal(formula);
        PosInOccurrence pio = constructPIO(formula);
        v = vn.rename(v, goal, pio);
        assertEquals("x", v.getProgramElementName().getProgramName());
    }


    @Test
    public void testInnerRename() {
        VariableNamer vn = services.getVariableNamer();
        ProgramVariable v, w;

        PosInOccurrence pio = constructPIO(formulaWithX);
        Goal goal = constructGoal(formulaWithX);

        v = vn.rename(y, goal, pio);
        assertEquals("y", v.getProgramElementName().getProgramName());

        v = vn.rename(xx, goal, pio);
        assertEquals("x", v.getProgramElementName().getProgramName());

        // proof.getNamespaces().programVariables().addSafely(v);
        addGlobal(goal, v);
        w = vn.rename(x, goal, pio);
        assertEquals("x_1", w.getProgramElementName().getProgramName());
        assertTrue(inGlobals(goal, v));

        // Reset progVar namespace which was altered due to addGlobal()
        proof.getNamespaces().setProgramVariables(new Namespace<>());
        testTemporaryNames(vn);
    }



    // public void testInnerRenameInTacletApps() {
    // VariableNamer vn = services.getVariableNamer();
    // ProgramVariable v;
    //
    // PosInOccurrence pio = constructPIO(formulaWithX);
    // Goal goal = constructGoal(formulaWithX);
    // proof.getNamespaces().programVariables().addSafely(xx);
    // addGlobal(goal, xx);
    // addTacletApp(goal, x);
    //
    // v = vn.rename(x, goal, pio);
    // assertFalse(inTacletApps(goal, x));
    // assertTrue(inTacletApps(goal, v));
    // }

    @Test
    public void testNameProposals() {
        VariableNamer vn = services.getVariableNamer();
        ProgramElementName proposal;

        PosInOccurrence pio = constructPIO(formulaWithVar_1);
        Goal goal = constructGoal(formulaWithVar_1);

        proposal = Objects.requireNonNull(
            vn.getNameProposalForSchemaVariable(null, variableSV, pio, null, null, services),
            "a name proposal for the schema variable must be found");
        assertEquals("var_2", proposal.toString());

        proof.getNamespaces().programVariables().addSafely(var_2);
        addGlobal(goal, var_2);

        proposal = Objects.requireNonNull(
            vn.getNameProposalForSchemaVariable("var", variableSV, pio, null, null, services),
            "a name proposal for the schema variable must be found");
        assertEquals("var_3", proposal.toString());
    }


    /**
     * Regression guard for #329: decoding an index must never rewrite the identifier. An index of 0
     * is written without a suffix, so a name ending in {@code _0} is a plain identifier, not
     * "basename + index".
     */
    @Test
    public void testParseNameKeepsIdentifierSpelling() {
        for (String name : new String[] { "para_0", "x_0", "x_1", "x_01", "x", "x_" }) {
            assertEquals(name, VariableNamer.parseName(name).toString());
        }
    }


    @Test
    public void testInnerRenameUniqueness() {
        VariableNamer vn = services.getVariableNamer();
        ProgramVariable v;

        PosInOccurrence pio = constructPIO(formulaWithX_1);
        Goal goal = constructGoal(formulaWithX_1);
        proof.getNamespaces().programVariables().addSafely(xx);
        addGlobal(goal, xx);
        addTacletApp(goal, x_2);

        v = vn.rename(x, goal, pio);
        assertEquals("x_2", v.getProgramElementName().getProgramName());
    }
}
