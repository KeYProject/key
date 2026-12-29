/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.expression.Assignment;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.reference.SuperConstructorReference;
import de.uka.ilkd.key.java.ast.reference.ThisConstructorReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.Break;
import de.uka.ilkd.key.java.ast.statement.Continue;
import de.uka.ilkd.key.java.ast.statement.LabeledStatement;
import de.uka.ilkd.key.java.ast.statement.LoopInit;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.While;
import de.uka.ilkd.key.java.visitor.InnerBreakAndContinueReplacer;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.api.Test;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static org.junit.jupiter.api.Assertions.*;

/**
 * tests the symbolic execution of the program meta constructs
 */
public class TestProgramMetaConstructs {
    private static final Logger LOGGER = LoggerFactory.getLogger(TestProgramMetaConstructs.class);

    @Test
    public void testDoBreak() {
        LabeledStatement labeledBlock = (LabeledStatement) ((StatementBlock) TacletForTests.parsePrg
        // ("{l1:l2:{l3:{l4:break l3; int i = 0;} int j=1;}}")).getChildAt(0);
        ("{l4:break l3; int i = 0; int j=1;}")).getChildAt(0);
        DoBreak rmLabel = new DoBreak(labeledBlock);

        ProgramElement result =
            rmLabel.transform(rmLabel.body(), new Services(AbstractProfile.getDefaultProfile()),
                SVInstantiations.EMPTY_SVINSTANTIATIONS)[0];
        assertTrue(result instanceof Break);
    }

    /**
     * tests AST walkers
     */
    @Test
    @Disabled
    public void testASTWalker() {
        ProgramElement block =
            TacletForTests.parsePrg("{int a=5; test1:test2:while (true) " + "{test3: {int j=3;}}}");
        JavaASTCollector coll =
            new JavaASTCollector(block, LabeledStatement.class);
        coll.start();
        assertEquals(3, coll.getNodes().size());

        ProgramElement block2 =
            TacletForTests.parsePrg("{while(true) {if (true) break; else continue;}}");
        WhileLoopTransformation trans =
            new WhileLoopTransformation(block2, new ProgramElementName("l1"),
                new ProgramElementName("l2"), new Services(AbstractProfile.getDefaultProfile()));
        trans.start();
        LOGGER.debug("Result:" + trans);
    }

    @Test
    public void testTypeOf() { // this is no really sufficient test
        Services services = new Services(AbstractProfile.getDefaultProfile());
        // but I can't access programs here
        StatementBlock block = (StatementBlock) TacletForTests.parsePrg(" { int i; int j; i=j; }");
        Expression expr = (Expression) ((Assignment) block.getStatementAt(2)).getChildAt(1);
        ProgramTransformer typeof = new TypeOf(expr);
        assertEquals("int",
            ((TypeRef) typeof.transform(expr, services, SVInstantiations.EMPTY_SVINSTANTIATIONS)[0])
                    .getName());
    }

    @Test
    public void testBugId183() {
        StatementBlock bl = (StatementBlock) TacletForTests.parsePrg("{ while ( true ) {} }");
        LoopStatement l = (LoopStatement) bl.getChildAt(0);
        UnwindLoop wlt = new UnwindLoop(
            SchemaVariableFactory.createProgramSV(new ProgramElementName("inner"),
                ProgramSVSort.LABEL, false),
            SchemaVariableFactory.createProgramSV(new ProgramElementName("outer"),
                ProgramSVSort.LABEL, false),
            l);

        SVInstantiations inst = SVInstantiations.EMPTY_SVINSTANTIATIONS;
        try {
            wlt.transform(l, new Services(AbstractProfile.getDefaultProfile()), inst);
        } catch (java.util.NoSuchElementException e) {
            fail(" Problem with empty while-blocks. See Bug #183 ");
        }

    }

    @Test
    public void testForInitUnfoldTransformer1() {
        forInitUnfoldTransformerTest("{ for (int i = 4, y = 42; i <= 6; i++) { } }",
            new String[] { "int i = 4, y = 42;" });
    }

    @Test
    public void testForInitUnfoldTransformer2() {
        forInitUnfoldTransformerTest("{ for (int i = 4; i <= 6; i++) { } }",
            new String[] { "int i = 4;" });
    }

    // By Dominic
    @Test
    public void testForInitUnfoldTransformer3() {
        forInitUnfoldTransformerTest(
            "{ int i = 4, z = 42; for (i++, i--, z = 17; i <= 6; i++) { } }",
            new String[] { "i++;", "i--;", "z = 17;" });
    }

    private void forInitUnfoldTransformerTest(String programBlock, String[] expectedStmts) {
        final ProgramElement block = TacletForTests.parsePrg(programBlock);

        final JavaASTCollector coll = new JavaASTCollector(block, LoopInit.class);
        coll.start();

        assertEquals(1, coll.getNodes().size());

        final ForInitUnfoldTransformer tf =
            new ForInitUnfoldTransformer((LoopInit) coll.getNodes().head());
        final Statement[] stmts = (Statement[]) tf.transform(coll.getNodes().head(),
            new Services(AbstractProfile.getDefaultProfile()),
            SVInstantiations.EMPTY_SVINSTANTIATIONS);

        assertEquals(expectedStmts.length, stmts.length);

        int i = 0;
        for (String stmt : expectedStmts) {
            assertEquals(stmt, stmts[i++].toString());
        }
    }

    /**
     * Tests that {@link EvaluateArgs} evaluates the qualifier and the argument of
     * {@code q.super(a)} into local variables. The call in the result has the two variables as
     * its qualifier and its argument.
     */
    @Test
    public void testEvaluateArgsOfQualifiedSuperConstructorCall() {
        final LocationVariable q = variable("q", "java.lang.Object");
        final LocationVariable a = variable("a", "int");

        final StatementBlock block =
            evaluateArgs(new SuperConstructorReference(q, new Expression[] { a }));

        assertEquals(3, block.getStatementCount());
        final VariableSpecification qualifier = declaration(block, 0);
        final VariableSpecification argument = declaration(block, 1);
        assertSame(q, qualifier.getInitializer());
        assertSame(a, argument.getInitializer());
        final SuperConstructorReference call = (SuperConstructorReference) block.getStatementAt(2);
        assertSame(qualifier.getProgramVariable(), call.getReferencePrefix());
        assertSame(argument.getProgramVariable(), call.getArguments().get(0));
    }

    /**
     * Tests that {@link EvaluateArgs} evaluates the argument of {@code this(a)} into a local
     * variable. The call in the result has the variable as its argument.
     */
    @Test
    public void testEvaluateArgsOfThisConstructorCall() {
        final LocationVariable a = variable("a", "int");

        final StatementBlock block =
            evaluateArgs(new ThisConstructorReference(new Expression[] { a }));

        assertEquals(2, block.getStatementCount());
        final VariableSpecification argument = declaration(block, 0);
        assertSame(a, argument.getInitializer());
        final ThisConstructorReference call = (ThisConstructorReference) block.getStatementAt(1);
        assertSame(argument.getProgramVariable(), call.getArguments().get(0));
    }

    @Test
    public void testForToWhileTransformationKeepsForOrder() {
        Services services = TacletForTests.services();
        ProgramElement root = TacletForTests
                .parsePrg("{ for (int i = 0; i < 3; i++) { int x = i; } }");
        ForToWhileTransformation transformation = new ForToWhileTransformation(root,
            new ProgramElementName("outer"), new ProgramElementName("inner"), services);

        transformation.start();

        String result = String.valueOf(transformation.result());
        assertTrue(result.contains("while"), result);
        assertTrue(result.indexOf("int i = 0") < result.indexOf("while"), result);
    }

    @Test
    public void testInnerBreakAndContinueReplacerLabelsJumps() {
        Services services = TacletForTests.services();
        ProgramElementName loopName = new ProgramElementName("loop");
        ProgramElementName breakLabel = new ProgramElementName("out");
        ProgramElementName continueLabel = new ProgramElementName("in");
        While loop = new While(BooleanLiteral.TRUE,
            new StatementBlock(ImmutableList.<Statement>of(new Break(loopName),
                new Continue(loopName))));
        StatementBlock root = new StatementBlock(ImmutableList.<Statement>of(loop));

        StatementBlock result = new InnerBreakAndContinueReplacer(root, List.of(loopName),
            breakLabel, continueLabel, services).replace();

        While transformed = (While) result.getChildAt(0);
        StatementBlock body = (StatementBlock) transformed.getBody();
        assertSame(breakLabel, ((Break) body.getChildAt(0)).getLabel());
        assertSame(continueLabel, ((Break) body.getChildAt(1)).getLabel());
    }

    private static LocationVariable variable(String name, String type) {
        return new LocationVariable(new ProgramElementName(name),
            new TypeRef(TacletForTests.services().getJavaInfo().getKeYJavaType(type)));
    }

    /** Returns the block by which {@link EvaluateArgs} replaces {@code call}. */
    private static StatementBlock evaluateArgs(ProgramElement call) {
        return (StatementBlock) new EvaluateArgs(call).transform(call, TacletForTests.services(),
            SVInstantiations.EMPTY_SVINSTANTIATIONS)[0];
    }

    /** Returns the variable that the statement at {@code index} of {@code block} declares. */
    private static VariableSpecification declaration(StatementBlock block, int index) {
        return ((LocalVariableDeclaration) block.getStatementAt(index))
                .getVariableSpecifications().get(0);
    }
}
