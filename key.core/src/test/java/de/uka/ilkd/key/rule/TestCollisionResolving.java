/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.util.Objects;

import de.uka.ilkd.key.control.instantiation_model.TacletFindModel;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.Name;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.TacletMatcher;
import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.prover.sequent.*;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * these tests are used to control if the collision mechanisms work correctly. Collisions may be:
 * collisions between variablesv, with the context or inside formula- and termsvs
 */
// JUnit creates the test state per test (@BeforeEach/@BeforeAll); the Initialization
// Checker cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class TestCollisionResolving {

    Sort s;
    Goal goal;
    Services services;

    @BeforeEach
    public void setUp() {
        TacletForTests.setStandardFile(TacletForTests.testRules);
        TacletForTests.parse();
        s = Objects
                .requireNonNull(TacletForTests.getSorts().lookup(new Name("s")),
                    "the s sort must exist in the test rules");

        services = TacletForTests.services();

        // build a goal (needed for creating TacletInstantiationsTableModel)
        Proof proof = new Proof("TestCollisionResolving", TacletForTests.initConfig());
        Sequent seq = JavaDLSequentKit.getInstance().getEmptySequent();

        Node node = new Node(proof, seq);
        TacletIndex tacletIndex = TacletIndexKit.getKit().createTacletIndex();
        // a null built-in rule index is intentional: the test goal needs no built-in rules
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        BuiltInRuleAppIndex builtInRuleAppIndex = new BuiltInRuleAppIndex(null);
        goal = new Goal(node, tacletIndex, builtInRuleAppIndex, proof.getServices());
    }

    @AfterEach
    // deliberate null reset after each test
    @SuppressWarnings({ "NullAway", "assignment.type.incompatible" })
    public void tearDown() {
        s = null;
        goal = null;
        services = null;
    }

    @Test
    public void testCollisionResolvingOfSchemaVariable() {
        // the term has to be built manually because we have to ensure
        // object equality of the LogicVariable x
        LogicVariable x = new LogicVariable(new Name("x"), s);
        Function p = new JFunction(new Name("p"), JavaDLTheory.FORMULA, s);
        Function q = new JFunction(new Name("q"), JavaDLTheory.FORMULA, s);

        JTerm t_x = services.getTermFactory().createTerm(x);
        JTerm t_p_x = services.getTermFactory().createTerm(p, new JTerm[] { t_x }, null, null);
        JTerm t_q_x = services.getTermFactory().createTerm(q, new JTerm[] { t_x }, null, null);
        TermBuilder tb = services.getTermBuilder();
        JTerm t_all_p_x = tb.all(x, t_p_x);
        JTerm t_ex_q_x = tb.ex(x, t_q_x);
        JTerm term = services.getTermFactory().createTerm(Junctor.AND, t_all_p_x, t_ex_q_x);
        FindTaclet coll_varSV =
            (FindTaclet) TacletForTests.getTaclet("TestCollisionResolving_coll_varSV").taclet();

        TacletApp result = NoPosTacletApp.createNoPosTacletApp(coll_varSV, coll_varSV.getMatcher()
                .matchFind(term, MatchConditions.EMPTY_MATCHCONDITIONS, services),
            services);

        SchemaVariable b = TacletForTests.getSchemaVariables().lookup(new Name("b"));
        SchemaVariable c = TacletForTests.getSchemaVariables().lookup(new Name("c"));
        SchemaVariable u = TacletForTests.getSchemaVariables().lookup(new Name("u"));
        SchemaVariable v = TacletForTests.getSchemaVariables().lookup(new Name("v"));

        SVInstantiations insts = result.instantiations();
        assertNotSame(((JTerm) insts.getInstantiation(b)).sub(0).op(),
            ((JTerm) insts.getInstantiation(c)).sub(0).op(),
            "Same object for different conceptual variables");
        assertSame(((JTerm) insts.getInstantiation(u)).op(),
            ((JTerm) insts.getInstantiation(b)).sub(0).op());
        assertSame(((JTerm) insts.getInstantiation(v)).op(),
            ((JTerm) insts.getInstantiation(c)).sub(0).op());
    }

    @Test
    public void testCollisionResolvingWithContext() {
        // the term has to be built manually because we have to ensure
        // object equality of the LogicVariable x
        LogicVariable x = new LogicVariable(new Name("x"), s);
        Function p = new JFunction(new Name("p"), JavaDLTheory.FORMULA, s);
        Function q = new JFunction(new Name("q"), JavaDLTheory.FORMULA, s);

        TermBuilder tb = services.getTermBuilder();

        final TermFactory tf = services.getTermFactory();

        JTerm t_x = tf.createTerm(x);
        JTerm t_p_x = tf.createTerm(p, new JTerm[] { t_x }, null, null);
        JTerm t_q_x = tf.createTerm(q, new JTerm[] { t_x }, null, null);


        JTerm t_ex_q_x = tb.ex(x, t_q_x);

        JTerm t_px_and_exxqx = tf.createTerm(Junctor.AND, t_p_x, t_ex_q_x);
        JTerm term = tb.all(x, t_px_and_exxqx);

        FindTaclet coll_varSV =
            (FindTaclet) TacletForTests.getTaclet("TestCollisionResolving_coll_context").taclet();

        PosInOccurrence pos =
            new PosInOccurrence(new SequentFormula(term), PosInTerm.getTopLevel().down(0), true);

        TacletApp result =
            PosTacletApp.createPosTacletApp(coll_varSV, coll_varSV.getMatcher().matchFind(
                term.sub(0), MatchConditions.EMPTY_MATCHCONDITIONS, services), pos, services);

        SchemaVariable b = TacletForTests.getSchemaVariables().lookup(new Name("b"));
        SchemaVariable c = TacletForTests.getSchemaVariables().lookup(new Name("c"));
        SchemaVariable u = TacletForTests.getSchemaVariables().lookup(new Name("u"));

        SVInstantiations insts = result.instantiations();
        assertNotSame(((JTerm) insts.getInstantiation(b)).sub(0).op(),
            ((JTerm) insts.getInstantiation(c)).sub(0).op(),
            "Same object for different conceptual variables");
        assertSame(((JTerm) insts.getInstantiation(u)).op(),
            ((JTerm) insts.getInstantiation(c)).sub(0).op());
    }

    @Test
    public void testVarNamespaceCreationWithContext() {
        JTerm term = TacletForTests.parseTerm("\\forall s x; p(x)");

        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestCollisionResolving_ns1").taclet();
        PosInOccurrence pos =
            new PosInOccurrence(new SequentFormula(term), PosInTerm.getTopLevel().down(0), true);
        TacletApp app = Objects
                .requireNonNull(
                    PosTacletApp.createPosTacletApp(taclet,
                        matchFindNoServices(taclet, term.sub(0)), pos, services),
                    "the taclet application must be valid");
        TacletApp app1 = Objects.requireNonNull(app.prepareUserInstantiation(services),
            "the user instantiation returns an application");
        assertSame(app, app1);
        TacletFindModel instModel = new TacletFindModel(app, TacletForTests.services(),
            TacletForTests.getNamespaces(), TacletForTests.getAbbrevs(), goal);

        boolean exceptionthrown = false;
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (IllegalStateException | SVInstantiationException e) {
            exceptionthrown = true;
        }
        assertTrue(exceptionthrown,
            "Calling the creation of TacletApps before Input should " + "throw exception");

        instModel.setValueAt("x", 1, 1);

        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (Exception e) {
            fail("The exception " + e + "has not been expected.");
        }

        assertNotNull(app);
    }

    @Test
    public void testVarNamespaceCreationWithPrefix() {
        TacletApp app = TacletForTests.getTaclet("TestCollisionResolving_ns2");
        TacletApp app1 = Objects.requireNonNull(app.prepareUserInstantiation(services),
            "the user instantiation returns an application");
        assertSame(app, app1);

        TacletFindModel instModel = new TacletFindModel(app, services,
            TacletForTests.getNamespaces(), TacletForTests.getAbbrevs(), goal);
        boolean exceptionthrown = false;
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (IllegalStateException | SVInstantiationException e) {
            exceptionthrown = true;
        }
        assertTrue(exceptionthrown,
            "Calling the creation of TacletApps before Input should " + "throw exception");
        SchemaVariable u = TacletForTests.getSchemaVariables().lookup(new Name("u"));
        if (instModel.getValueAt(0, 0) == u) {
            instModel.setValueAt("x", 0, 1);
            instModel.setValueAt("f(x)", 1, 1);
        } else {
            instModel.setValueAt("f(x)", 0, 1);
            instModel.setValueAt("x", 1, 1);
        }
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (Exception e) {
            fail("The exception " + e + "has not been expected.");
        }
        assertNotNull(app);

    }

    @Test
    public void testNameConflict1() {
        Services services = new Services(AbstractProfile.getDefaultProfile());
        SchemaVariable u = TacletForTests.getSchemaVariables().lookup(new Name("u"));
        SchemaVariable v = TacletForTests.getSchemaVariables().lookup(new Name("v"));
        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestCollisionResolving_name_conflict").taclet();
        final ImmutableList<SequentFormula> semiseq =
            ImmutableList
                    .singleton(new SequentFormula(TacletForTests.parseTerm("\\forall s x; p(x)")))
                    .append(new SequentFormula(TacletForTests.parseTerm("\\exists s x; p(x)")));
        Sequent seq = JavaDLSequentKit.createSuccSequent(semiseq);
        PosInOccurrence pos =
            new PosInOccurrence(semiseq.get(0), PosInTerm.getTopLevel(), false);

        NoPosTacletApp app0 = NoPosTacletApp.createNoPosTacletApp(taclet);
        app0 = Objects
                .requireNonNull(app0.matchFind(pos, services), "the taclet must match the formula");
        app0 = (NoPosTacletApp) app0.findIfFormulaInstantiations(seq, services).head();
        TacletApp app = Objects
                .requireNonNull(app0.setPosInOccurrence(pos, services), "the position must be set");
        /*
         * IList<SVInstantiations> sviList=taclet.matchIf (seq,
         * taclet.match(semiseq.get(0).formula(), taclet.find(),
         * MatchConditions.EMPTY_MATCHCONDITIONS, null, Constraint.BOTTOM), null); ITacletApp app =
         * PosTacletApp.createPosTacletApp(taclet, sviList.head(), pos);
         */
        TacletApp app1 = Objects
                .requireNonNull(app.prepareUserInstantiation(services),
                    "a new taclet app is created for the user instantiation");
        assertNotSame(app, app1,
            "A different ITacletApp should have been created to resolve" + " name conflicts");

        assertNotEquals(((JTerm) app1.instantiations().getInstantiation(u)).op().name(),
            ((JTerm) app1.instantiations().getInstantiation(v)).op().name(),
            "The names of the instantiations of u and v should be different");
    }

    @Test
    public void testNameConflictAfterInput() throws SVInstantiationException {

        TacletApp app = TacletForTests.getTaclet("TestCollisionResolving_name_conflict2");
        TacletApp app1 = Objects.requireNonNull(app.prepareUserInstantiation(services),
            "the user instantiation returns an application");
        assertSame(app, app1);

        TacletFindModel instModel = new TacletFindModel(app, services,
            TacletForTests.getNamespaces(), TacletForTests.getAbbrevs(), goal);
        boolean exceptionthrown = false;
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (IllegalStateException | SVInstantiationException e) {
            exceptionthrown = true;
        }
        assertTrue(exceptionthrown,
            "Calling the creation of TacletApps before Input should " + "throw exception");
        SchemaVariable u = TacletForTests.getSchemaVariables().lookup(new Name("u"));
        SchemaVariable v = TacletForTests.getSchemaVariables().lookup(new Name("v"));
        SchemaVariable w0 = TacletForTests.getSchemaVariables().lookup(new Name("w0"));
        for (int i = 0; i < 3; i++) {
            if (instModel.getValueAt(i, 0) == u) {
                instModel.setValueAt("x", i, 1);
            }
            if (instModel.getValueAt(i, 0) == v) {
                instModel.setValueAt("x", i, 1);
            }
            if (instModel.getValueAt(i, 0) == w0) {
                instModel.setValueAt("f(x)", i, 1);
            }
        }
        exceptionthrown = false;
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (IllegalStateException | SVInstantiationException e) {
            exceptionthrown = true;
        }
        assertTrue(exceptionthrown, "As names of instantiations of VarSVs u and v in prefix of w0"
            + "are equal, an exception should be thrown.");
        // next attempt
        for (int i = 0; i < 3; i++) {
            if (instModel.getValueAt(i, 0) == u) {
                instModel.setValueAt("y", i, 1);
            }
            if (instModel.getValueAt(i, 0) == v) {
                instModel.setValueAt("x", i, 1);
            }
            if (instModel.getValueAt(i, 0) == w0) {
                instModel.setValueAt("f(x)", i, 1);
            }
        }
        app = instModel.createTacletAppFromVarInsts();

        assertNotNull(app, "Correct instantiation input should be honored!");
    }

    /*
     * COMMENTED OUT! It has to be checked if the instantiation checking is to restrictive. public
     * void testNameConflictWithContext() {
     *
     * SchemaVariable v = TacletForTests.getVariables().lookup(new Name("v")); FindTaclet taclet =
     * (FindTaclet) TacletForTests.getTaclet
     * ("TestCollisionResolving_name_conflict_with_context").taclet(); Semisequent semiseq =
     * Semisequent.EMPTY_SEMISEQUENT .insert(0, new SequentFormula(TacletForTests.parseTerm("ex x:s"
     * +".p(x)"))) .insert(1, new SequentFormula(TacletForTests.parseTerm("all x:s" +".p(x)")));
     * Sequent seq=Sequent.createSuccSequent(semiseq); PosInOccurrence pos=new
     * PosInOccurrence(semiseq.get(1), PosInTerm.TOP_LEVEL.down(0), seq); IList<SVInstantiations>
     * sviList=taclet.matchIf (seq, taclet.match(semiseq.get(1).formula().sub(0), taclet.find(),
     * taclet.createInitialInstantiation())); ITacletApp app =
     * PosTacletApp.createPosTacletApp(taclet, sviList.head(), pos); ITacletApp
     * app1=app.prepareUserInstantiation();
     * assertTue("A different ITacletApp should have been created to resolve" +" name conflicts",
     * app!=app1); assertTrue("The names of x and the instantiations of v should be different",
     * !(new Name("x")).equals (((Term)app1.instantiations().getInstantiation(v)).op().name()));
     *
     * }
     *
     */

    @Test
    public void testNameConflictWithContextAfterInput() throws SVInstantiationException {

        FindTaclet taclet = (FindTaclet) TacletForTests
                .getTaclet("TestCollisionResolving_name_conflict_with_context2").taclet();
        JTerm term = TacletForTests.parseTerm("\\forall s x; p(x)");
        PosInOccurrence pos =
            new PosInOccurrence(new SequentFormula(term), PosInTerm.getTopLevel().down(0), true);
        MatchResultInfo mc = matchFindNoServices(taclet, term.sub(0));
        TacletApp app = Objects
                .requireNonNull(PosTacletApp.createPosTacletApp(taclet, mc, pos, services),
                    "the taclet application must be valid");
        TacletApp app1 = Objects.requireNonNull(app.prepareUserInstantiation(services),
            "the user instantiation returns an application");
        assertSame(app, app1, "Actually there are no conflicts yet.");
        TacletFindModel instModel = new TacletFindModel(app, services,
            TacletForTests.getNamespaces(), TacletForTests.getAbbrevs(), goal);
        boolean exceptionthrown = false;
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (IllegalStateException | SVInstantiationException e) {
            exceptionthrown = true;
        }
        assertTrue(exceptionthrown,
            "Calling the creation of TacletApps before Input should " + "throw exception");
        SchemaVariable v = TacletForTests.getSchemaVariables().lookup(new Name("v"));
        SchemaVariable w0 = TacletForTests.getSchemaVariables().lookup(new Name("w0"));
        for (int i = 1; i < 3; i++) {
            if (instModel.getValueAt(i, 0) == v) {
                instModel.setValueAt("x", i, 1);
            }
            if (instModel.getValueAt(i, 0) == w0) {
                instModel.setValueAt("f(x)", i, 1);
            }
        }
        exceptionthrown = false;
        try {
            app = instModel.createTacletAppFromVarInsts();
        } catch (IllegalStateException | SVInstantiationException e) {
            exceptionthrown = true;
        }
        assertTrue(exceptionthrown, "As names of x and instantiations of VarSV v in prefix of w0"
            + "are equal, an exception should be thrown.");
        // next attempt
        for (int i = 1; i < 3; i++) {
            if (instModel.getValueAt(i, 0) == v) {
                instModel.setValueAt("y", i, 1);
            }
            if (instModel.getValueAt(i, 0) == w0) {
                instModel.setValueAt("f(x)", i, 1);
            }
        }
        app = instModel.createTacletAppFromVarInsts();
        assertNotNull(app, "Correct instantiation input should be honored!");

    }

    /**
     * Looks up a schema variable of the test rules and requires it to exist.
     */
    private static SchemaVariable lookupSV(String name) {
        return Objects
                .requireNonNull(TacletForTests.getSchemaVariables().lookup(new Name(name)),
                    "schema variable " + name);
    }

    // the SVs of the test taclets are always instantiated by a successful match
    private static JTerm inst(SVInstantiations insts, SchemaVariable sv) {
        return Objects
                .requireNonNull((JTerm) insts.getInstantiation(sv), "instantiation of " + sv);
    }

    /**
     * Matches the term against the find term of the taclet using the given services and creates
     * the corresponding NoPosTacletApp.
     */
    private static NoPosTacletApp matchToNoPosTacletApp(FindTaclet taclet, JTerm term,
            Services services) {
        TacletMatcher matcher =
            Objects.requireNonNull(taclet.getMatcher(), "the taclet has a matcher");
        MatchResultInfo matchCond = Objects
                .requireNonNull(matcher.matchFind(term, MatchConditions.EMPTY_MATCHCONDITIONS,
                    services),
                    "the term must match the taclet");
        return Objects.requireNonNull(
            NoPosTacletApp.createNoPosTacletApp(taclet, matchCond, services),
            "the taclet application must be valid");
    }

    /**
     * Matches the term against the find term of the taclet using the given services and creates
     * the corresponding positioned TacletApp.
     */
    private static PosTacletApp matchToPosTacletApp(FindTaclet taclet, JTerm term,
            Services services, PosInOccurrence pos) {
        TacletMatcher matcher =
            Objects.requireNonNull(taclet.getMatcher(), "the taclet has a matcher");
        MatchResultInfo matchCond = Objects
                .requireNonNull(matcher.matchFind(term, MatchConditions.EMPTY_MATCHCONDITIONS,
                    services),
                    "the term must match the taclet");
        return Objects.requireNonNull(
            PosTacletApp.createPosTacletApp(taclet, matchCond, pos, services),
            "the taclet application must be valid");
    }

    // a null services argument is deliberate: the test taclets match pure logic terms
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private static MatchResultInfo matchFindNoServices(FindTaclet taclet, JTerm term) {
        return Objects
                .requireNonNull(
                    Objects.requireNonNull(taclet.getMatcher(), "the taclet has a matcher")
                            .matchFind(term, MatchConditions.EMPTY_MATCHCONDITIONS, null),
                    "the term must match the taclet");
    }
}
