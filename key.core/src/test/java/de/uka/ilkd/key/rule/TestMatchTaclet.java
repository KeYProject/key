/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.io.File;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.MethodFrame;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.SortImpl;
import de.uka.ilkd.key.proof.TacletIndex;
import de.uka.ilkd.key.proof.TacletIndexKit;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.proof.rulefilter.IHTacletFilter;
import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.prover.sequent.*;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;


/**
 * tests if match checks the variable conditions in Taclets.
 */
// JUnit creates the test state per test (@BeforeEach/@BeforeAll); the Initialization
// Checker cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class TestMatchTaclet {

    public static final MatchResultInfo EMPTY_MATCHCONDITIONS =
        de.uka.ilkd.key.rule.MatchConditions.EMPTY_MATCHCONDITIONS;
    private TermBuilder TB;

    FindTaclet if_addrule_conflict;
    FindTaclet find_addrule_conflict;
    FindTaclet if_find_clash;
    FindTaclet if_add_no_clash;
    FindTaclet not_free_conflict;
    FindTaclet all_left;
    FindTaclet assign_n;
    TacletApp close_rule;
    // only ever set to null in tearDown(), never read
    @Nullable
    JTerm matchExc;
    Taclet[] conflict;
    Services services;


    @BeforeEach
    public void setUp() {
        File ruleFile = new File(
            HelperClassForTests.TESTCASE_DIRECTORY + "/../de/uka/ilkd/key/rule/testRuleMatch.txt");
        assertTrue(ruleFile.exists(), "File '" + ruleFile + "' does not exist.");
        TacletForTests.setStandardFile(ruleFile.getAbsolutePath());
        TacletForTests.parse();

        services = TacletForTests.services();
        LocationVariable i = new LocationVariable(new ProgramElementName("i"),
            new TypeRef(Objects
                    .requireNonNull(services.getJavaInfo().getKeYJavaType("int"),
                        "the int type must be available")));
        services.getNamespaces().programVariables().add(i);

        TB = services.getTermBuilder();

        all_left = (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_for_all").taclet();
        if_addrule_conflict = (FindTaclet) TacletForTests.getTaclet("if_addrule_clash").taclet();

        find_addrule_conflict =
            (FindTaclet) TacletForTests.getTaclet("find_addrule_clash").taclet();

        if_find_clash = (FindTaclet) TacletForTests.getTaclet("if_find_clash").taclet();

        if_add_no_clash = (FindTaclet) TacletForTests.getTaclet("if_add_no_clash").taclet();

        not_free_conflict = (FindTaclet) TacletForTests.getTaclet("not_free_conflict").taclet();
        close_rule = TacletForTests.getTaclet("close_rule");

        conflict = new Taclet[4];
        conflict[0] = TacletForTests.getTaclet("test_rule_one").taclet();
        conflict[1] = TacletForTests.getTaclet("test_rule_two").taclet();
        conflict[2] = TacletForTests.getTaclet("test_rule_three").taclet();
        conflict[3] = TacletForTests.getTaclet("test_rule_four").taclet();

        assign_n = (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_assign_n").taclet();

    }

    @AfterEach
    // deliberate null reset after each test
    @SuppressWarnings({ "NullAway", "assignment.type.incompatible" })
    public void tearDown() {
        if_addrule_conflict = null;
        find_addrule_conflict = null;
        if_find_clash = null;
        if_add_no_clash = null;
        not_free_conflict = null;
        all_left = null;
        assign_n = null;
        close_rule = null;
        matchExc = null;
        conflict = null;
        services = null;
    }


    @Test
    public void testProgramMatch4() {
        JTerm match =
            TacletForTests.parseTerm("\\<{{while (1==1) {if (1==2) {break;}} return 1==3;}}\\>A");

        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_while0").taclet();

        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "the term must match the taclet");
    }


    @Test
    public void testListSVDirectActiveStatement() {
        // A context block with a list statement schema variable (#slist) DIRECTLY as its active
        // statement: the block is variable-arity, so the compiled context match takes its
        // cursor-walking phase 3 (a greedy list-SV run) instead of the one-child-per-statement
        // fast path. Also a regression guard for the plan bridges, which must never invoke
        // ListSVPlan.compile() standalone (it throws).
        JTerm match = TacletForTests.parseTerm("\\<{ return 1==2; return 1==3; }\\>A");
        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_slist_context").taclet();
        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "the #slist context taclet should match the whole block");
    }


    @Test
    public void testVarOccursInIfAndAddRule() {

        JTerm match = TacletForTests.parseTerm("\\forall testSort z; (p(z) -> A)");
        assertEquals(1, match.arity());

        // test at the subformula p(z) -> A that has a free variable
        // therefore no match should be found

        Sequent seq = JavaDLSequentKit.createSequent(
            ImmutableList.singleton(new SequentFormula(match.sub(0))),
            ImmutableList.nil());

        assertEquals(0,
            NoPosTacletApp.createNoPosTacletApp(if_addrule_conflict)
                    .findIfFormulaInstantiations(seq, services).size(),
            "An area conflict should happen because there is a free"
                + " variable and the matching part is in the if and addrule");

        // we bind the free variable now a match should be found
        seq = JavaDLSequentKit.createSequent(
            ImmutableList.singleton(new SequentFormula(match)),
            ImmutableList.nil());

        assertNotEquals(0,
            NoPosTacletApp.createNoPosTacletApp(if_addrule_conflict)
                    .findIfFormulaInstantiations(seq, services).size(),
            "No area conflict should happen because all variables are bound.");
    }


    @Test
    public void testVarOccursInFindAndAddRule() {
        JTerm match = TacletForTests.parseTerm("\\forall testSort z; (p(z) -> A)");


        // seq contains term that can match but has a free variable, so
        // matching to a should be not possible

        // the match succeeds, the application fails: the free variable conflicts with find
        MatchResultInfo mc = matchFind(find_addrule_conflict, match.sub(0), services);
        PosTacletApp app = PosTacletApp.createPosTacletApp(find_addrule_conflict,
            Objects.requireNonNull(mc, "the term must match the taclet").getInstantiations(),
            new PosInOccurrence(new SequentFormula(match), PosInTerm.getTopLevel().down(0), true),
            services);


        assertNull(app,
            "A match has been found but there is a free variable in"
                + " the term that has been matched and therefore an area"
                + " conflict with find and addrule should have happened.");

        // var is not free, match should be found
        mc = matchFind(find_addrule_conflict, match, services);
        app = Objects.requireNonNull(PosTacletApp.createPosTacletApp(find_addrule_conflict,
            Objects.requireNonNull(mc, "the term must match the taclet").getInstantiations(),
            new PosInOccurrence(new SequentFormula(match), PosInTerm.getTopLevel(), true),
            services),
            "A match should have been found,"
                + " because here there formerly free variable is bound.");
    }


    @Test
    public void testRWVarOccursFindAndIf() {
        // the find expression is not a sequent, therefore find and if
        // are two different areas and if find matches a term that
        // contains a free variable, no match should be possible
        // seq contains term that can match but has a free variable, so
        // matching to a should be not possible
        JTerm match = TacletForTests.parseTerm("\\forall testSort z; (p(z) -> A)");
        // the match succeeds, the application fails: the free variable occurs in two areas
        MatchResultInfo mc = matchFind(if_find_clash, match.sub(0), services);
        TacletApp app = PosTacletApp
                .createPosTacletApp(if_find_clash,
                    Objects.requireNonNull(mc, "the term must match the taclet")
                            .getInstantiations(),
                    new PosInOccurrence(new SequentFormula(match.sub(0)),
                        PosInTerm.getTopLevel().down(0), true),
                    services);

        assertNull(app, "Match found but match term contains free var and"
            + "matching var occurs in two instantiation areas" + " (if and find)");


        Objects.requireNonNull(matchFind(if_find_clash, match, services), "Match not found");
    }

    @Test
    public void testRWVarOccursInAddAndIf() {
        // no clash should happen because in this case the add and if
        // sections are the same area
        JTerm match = TacletForTests.parseTerm("\\forall testSort z; (p(z) -> A)");

        Objects.requireNonNull(matchFind(if_add_no_clash, match.sub(0), services),
            "Match not found but should exist" + " because add and if are same area");
    }


    @Test
    public void testXNotFreeInYConflict() {
        JTerm free_in = TacletForTests.parseTerm("\\forall testSort z; (p(z) & p(f(z)))");
        // matching the not_free_conflict Taclet with (P(f(z),z) should
        // result in a conflict, because z is free in f(z) but
        // the Taclet demands z not free in f(z)
        // the match succeeds; the application is rejected by the "not free in" condition
        MatchResultInfo freeIn = matchFind(not_free_conflict, free_in, services);
        assertNull(
            NoPosTacletApp.createNoPosTacletApp(not_free_conflict,
                Objects.requireNonNull(freeIn, "the term must match the taclet"),
                services),
            "Match should not be found because of conflict with " + "..not free in..");

        JTerm not_free_in = TacletForTests.parseTerm("\\forall testSort z; (p(z) & p(c))");
        // the match succeeds and the "not free in" condition is satisfied
        MatchResultInfo notFreeIn = matchFind(not_free_conflict, not_free_in, services);
        Objects.requireNonNull(
            NoPosTacletApp.createNoPosTacletApp(not_free_conflict,
                Objects.requireNonNull(notFreeIn, "the term must match the taclet"),
                services),
            "Match should be found because .. not free in.. " + "is not relevant");
    }


    @Test
    public void testCloseWithBoundRenaming() {
        JTerm closeable_one = TacletForTests.parseTerm("\\forall testSort z; p(z)");
        JTerm closeable_two = TacletForTests.parseTerm("\\forall testSort y; p(y)");
        Sequent seq = JavaDLSequentKit.createSequent(
            ImmutableList.singleton(new SequentFormula(closeable_one)),
            ImmutableList.singleton(new SequentFormula(closeable_two)));
        TacletIndex index = TacletIndexKit.getKit().createTacletIndex();
        index.add(close_rule.taclet());
        PosInOccurrence pio =
            new PosInOccurrence(new SequentFormula(closeable_two), PosInTerm.getTopLevel(), false);

        TacletApp tacletApp =
            index.getSuccedentTaclet(pio, new IHTacletFilter(true, ImmutableList.nil()), services)
                    .iterator().next();
        assertTrue(tacletApp.findIfFormulaInstantiations(seq, services).size() > 0,
            "Match should be possible(modulo renaming)");
    }

    // a greater test
    @Test
    public void testConflict() {
        JTerm match = TacletForTests.parseTerm("p1(m1(n))");
        for (int i = 0; i < conflict.length; i++) {
            assertNull(matchFind(conflict[i], match, services),
                "Match should not be found because of area conflict:" + i);
        }
    }

    // test match of update terms
    @Test
    public void testUpdateMatch() {
        JTerm match = TacletForTests.parseTerm("\\<{}\\>{i:=2}(\\forall nat z; (q1(z)))", services,
            services.getNamespaces());
        match = match.sub(0);
        Objects.requireNonNull(matchFind(all_left, match, services),
            "Instantiations should be found as updates can be ignored if "
                + "only the term that is matched has an update and the "
                + "template it is matched to has none.");

        JTerm match2 = TacletForTests.parseTerm("\\<{int i;}\\>{i:=Z(2(#))} true", services,
            services.getNamespaces());
        match2 = match2.sub(0);
        Objects.requireNonNull(matchFind(assign_n, match2, services),
            "Instantiations should be found.");
    }


    @Test
    public void testProgramMatchEmptyBlock() {
        JTerm match = TacletForTests.parseTerm("\\<{ }\\>true ", services);
        FindTaclet taclet = (FindTaclet) TacletForTests.getTaclet("empty_diamond").taclet();
        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services));

        match = TacletForTests.parseTerm("\\<{ {} }\\>true ");
        taclet = (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_empty_block").taclet();

        mc = Objects.requireNonNull(matchFind(taclet, match, services));

        match = TacletForTests.parseTerm("\\<{ {int i = 0;} }\\>true ", services);
        mc = matchFind(taclet, match, services);

        assertNull(mc, "The block is not empty");

    }

    // Assume A is a supersort of B. Then a term SV of sort A should match
    // a term of sort B. (assertNotNull)
    @Test
    public void testWithSubSortsTermSV() {
        Sort osort1 = Objects
                .requireNonNull(TacletForTests.getSorts().lookup(new Name("Obj")),
                    "the Obj sort must exist in the test rules");
        Sort osort2 = new SortImpl(new Name("os2"), osort1);
        Sort osort3 = new SortImpl(new Name("os3"), osort1);
        Sort osort4 = new SortImpl(new Name("os4"),
            DefaultImmutableSet.<Sort>nil().add(osort2).add(osort3), false);
        Function v4 = new JFunction(new Name("v4"), osort4, new Sort[0]);
        JTerm match = TB.tf().createTerm(v4);
        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_subsort_termSV").taclet();
        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "the term must match the taclet");
    }

    // Assume A is a supersort of B. Then a variable SV of sort A should _NOT_
    // match a logic variable of sort B. (assertNull)
    @Test
    public void testWithSubSortsVariableSV() {
        Sort osort1 = Objects
                .requireNonNull(TacletForTests.getSorts().lookup(new Name("Obj")),
                    "the Obj sort must exist in the test rules");
        Sort osort2 = new SortImpl(new Name("os2"), osort1);
        Sort osort3 = new SortImpl(new Name("os3"), osort1);
        Sort osort4 = new SortImpl(new Name("os4"),
            DefaultImmutableSet.<Sort>nil().add(osort2).add(osort3), false);
        Function aPred = TacletForTests.getFunctions().lookup(new Name("A"));
        JTerm sub = TB.tf().createTerm(aPred);
        JTerm match = TB.all(new LogicVariable(new Name("lv"), osort4), sub);
        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_subsort_variableSV").taclet();
        MatchResultInfo mc = matchFind(taclet, match, services);
        assertNull(mc);
    }

    @Test
    public void testNoContextMatching() {
        JTerm match = TacletForTests.parseTerm("\\<{{ int i = 0;}}\\>true ");
        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_nocontext").taclet();
        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "No context matching corrupt.");
    }

    @Test
    public void testNoContextFixedStatementMatching() {
        // a modality program that is a plain StatementBlock (no .. / ... context markers) whose
        // statements are fixed (non-list): the whole block is matched structurally, exact size
        JTerm match =
            TacletForTests.parseTerm("\\<{ i = 1; }\\>true ", services, services.getNamespaces());
        FindTaclet taclet = (FindTaclet) TacletForTests
                .getTaclet("TestMatchTaclet_nocontext_fixed_statements").taclet();
        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "non-context fixed-statement program should match");
    }

    @Test
    public void testPrefixMatching() {
        JTerm match = TacletForTests.parseTerm("\\<{return;}\\>true ");
        StatementBlock prg = (StatementBlock) match.javaBlock().program();
        ExecutionContext ec = new ExecutionContext(
            new TypeRef(new KeYJavaType(PrimitiveType.JAVA_BYTE, new SortImpl(new Name("byte")))),
            null, new LocationVariable(new ProgramElementName("testVar"),
                new SortImpl(new Name("testSort"))));
        MethodFrame mframe = new MethodFrame(null, ec, prg);
        match = TB.dia(JavaBlock.createJavaBlock(new StatementBlock(mframe)), match.sub(0));
        FindTaclet taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_methodframe").taclet();
        MatchResultInfo mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "Method-Frame should match");

        JTerm termWithPV =
            TacletForTests.parseTerm("\\<{int i;}\\>i=0", services, services.getNamespaces());
        match = TacletForTests.parseTerm("\\<{return 2;}\\>true ");
        prg = (StatementBlock) match.javaBlock().program();
        mframe = new MethodFrame((IProgramVariable) termWithPV.sub(0).sub(0).op(), ec, prg);
        match = TB.dia(JavaBlock.createJavaBlock(new StatementBlock(mframe)), match.sub(0));
        taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_methodframe_value").taclet();
        mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "Method-Frame with return value should match");

    }

    @Test
    public void testBugsThathaveBeenRemoved() {

        JTerm match = TacletForTests.parseTerm("\\<{ int i = 0; }\\>true ");
        FindTaclet taclet = (FindTaclet) TacletForTests
                .getTaclet("TestMatchTaclet_eliminate_variable_declaration").taclet();
        MatchResultInfo mc = matchFind(taclet, match, services);

        assertNull(mc,
            "The reason for this bug was related to the introduction of "
                + "statementlist schemavariables and that we could not end the "
                + "match if the size of nonterminalelements was unequal "
                + "The solution was to weaken the check for statement blocks but NOT "
                + "for other statement or expressions containers. The bug occured because "
                + "the weaker test was also " + "performed for expressions.");

        match = TacletForTests.parseTerm("\\<{ {{throw null;} int i = 0;} }\\>true ");
        taclet = (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_throw_in_block").taclet();
        mc = matchFind(taclet, match, services);
        assertNull(mc, "No match expected.");

        match = TacletForTests.parseTerm("\\<{{ int l1=1;} if (true);}\\>true");
        taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_elim_double_block").taclet();
        mc = matchFind(taclet, match, services);
        assertNull(mc, "Removed bug #118. No match expected.");

        match = TacletForTests.parseTerm("\\<{ {} {int i;} }\\> true");
        taclet = (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_wrap_blocks").taclet();
        mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "Bug originally failed to match the first empty block.");

        match = TacletForTests.parseTerm("\\<{ {} {int i;} }\\> true");
        taclet = (FindTaclet) TacletForTests
                .getTaclet("TestMatchTaclet_wrap_blocks_two_empty_lists").taclet();
        mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "Bug originally failed to match the first empty block,"
                + " because of he was not able to match two succeeding empty lists.");

        match = TacletForTests.parseTerm("\\<{ {{}} {} }\\> true");
        taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_remove_empty_blocks").taclet();
        mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "Bug matching empty blocks using list svs.");

        match = TacletForTests.parseTerm("\\<{ { int i; } {} }\\> true");
        taclet =
            (FindTaclet) TacletForTests.getTaclet("TestMatchTaclet_bug_matching_lists").taclet();
        mc = Objects.requireNonNull(matchFind(taclet, match, services),
            "List matching bug.");

    }

    @Test
    public void testInsequentStateRestriction() {
        FindTaclet restrictedTaclet =
            (FindTaclet) TacletForTests.getTaclet("testInsequentState").taclet();
        FindTaclet unrestrictedTaclet =
            (FindTaclet) TacletForTests.getTaclet("testInsequentState_2").taclet();

        JTerm match =
            TacletForTests.parseTerm("{ i := 0 } (i = 0)", services, services.getNamespaces());
        MatchResultInfo mc = matchFind(restrictedTaclet, match, services);
        assertNull(mc, "Test inSequentState failed: matched on term with update prefix");

        mc = Objects.requireNonNull(matchFind(unrestrictedTaclet, match, services),
            "Test inSequentState failed: did not match on term with update prefix");

        match = TacletForTests.parseTerm("i = 0", services, services.getNamespaces());
        mc = Objects.requireNonNull(matchFind(restrictedTaclet, match, services),

            "Test inSequentState failed: did not match on term with without update prefix");

        mc = Objects.requireNonNull(matchFind(unrestrictedTaclet, match, services),


            "Test inSequentState failed: did not match on term with without update prefix");
    }

    /**
     * Matches the given term against the find term of the given taclet.
     *
     * @return the match result or {@code null} if matching failed
     */
    private static @Nullable MatchResultInfo matchFind(Taclet taclet, JTerm term,
            Services services) {
        return Objects
                .requireNonNull(taclet.getMatcher(), "the taclet has a matcher")
                .matchFind(term, EMPTY_MATCHCONDITIONS, services);
    }

}
