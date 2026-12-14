/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.logic.sort.ArraySort;
import de.uka.ilkd.key.logic.sort.SortImpl;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.Metavariable;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;


// most Code are copyed from Logic.TestUpdateFactory

// The fixtures are assigned in @BeforeEach; the Initialization Checker cannot see that lifecycle.
@SuppressWarnings("initialization.fields.uninitialized")
public class TestTriggersSet {

    private Proof proof;

    private final Namespace<QuantifiableVariable> variables = new Namespace<>();

    private final Namespace<Function> functions = new Namespace<>();

    private final Namespace<Sort> sorts = new Namespace<>();

    // sort
    private Sort r;
    private Sort s;
    private Sort t;
    // private Sort ints ;


    // constant function
    private Function r_a;
    private Function r_b;
    private Function r_c;

    private Function s_a;
    private Function s_b;
    private Function s_c;

    private Function t_a;
    private Function t_b;
    private Function t_c;

    // Rigid function
    private Function frr; // r->r
    private Function f2rr; // r->r
    private Function fsr; // s-> r
    private Function ftr; // t->r
    private Function fstr;// s->t->r
    private Function frstr;// r->s->t->r;

    private Function gss; // s->s
    private Function grs; // r->s
    private Function gts; // t->s
    private Function grts; // r->t->s
    private Function grsts;// r->s->t->s

    private Function htt; // t->t
    private Function hrt; // r -> t
    private Function hst; // s->t
    private Function hrst;// r->s->t
    private Function hrstt;// t->s->t->t

    // Formular function
    private Function pp;// Formula->Formula
    private Function pr;// r->Formula
    private Function ps;// s->Formula
    private Function pt;// t->Formula
    private Function prs;// r->s->Formula
    private Function pst;// s->t->Formula
    private Function prt;// r->t->Formula
    private Function prst;// r->s->t->Formula
    // private Function pi;//ints->Formula
    private Goal g;

    // JUnit initializes these fields per test (@BeforeEach); the Initialization Checker
    // cannot see that lifecycle.
    @SuppressWarnings("initialization.fields.uninitialized")
    public TestTriggersSet() {
        super();
    }

    @BeforeEach
    @SuppressWarnings("deprecation") // Proof.add and NamespaceSet ctor are deprecated
    public void setUp() {
        // sort
        r = new SortImpl(new Name("r"));
        s = new SortImpl(new Name("s"));
        t = new SortImpl(new Name("t"));
        // ints =
        // ProofSettings.DEFAULT_SETTINGS.getLDTSettings().getIntegerSemantics().getIntSort();
        sorts.add(r);
        sorts.add(s);
        sorts.add(t);
        // sorts.add(ints);

        // constant
        r_a = new JFunction(new Name("r_a"), r, new Sort[0]);
        r_b = new JFunction(new Name("r_b"), r, new Sort[0]);
        r_c = new JFunction(new Name("r_c"), r, new Sort[0]);
        functions.add(r_a);
        functions.add(r_b);
        functions.add(r_c);

        s_a = new JFunction(new Name("s_a"), s, new Sort[0]);
        s_b = new JFunction(new Name("s_b"), s, new Sort[0]);
        s_c = new JFunction(new Name("s_c"), s, new Sort[0]);
        functions.add(s_a);
        functions.add(s_b);
        functions.add(s_c);

        t_a = new JFunction(new Name("t_a"), s, new Sort[0]);
        t_b = new JFunction(new Name("t_b"), s, new Sort[0]);
        t_c = new JFunction(new Name("t_c"), s, new Sort[0]);
        functions.add(t_a);
        functions.add(t_b);
        functions.add(t_c);


        // function
        frr = new JFunction(new Name("frr"), r, r);
        f2rr = new JFunction(new Name("f2rr"), r, r);
        fsr = new JFunction(new Name("fsr"), r, s);
        ftr = new JFunction(new Name("ftr"), r, t);
        fstr = new JFunction(new Name("fst"), r, s, t);
        frstr = new JFunction(new Name("frstr"), r, r, s, t);

        functions.add(frr);
        functions.add(f2rr);
        functions.add(fsr);
        functions.add(ftr);
        functions.add(fstr);
        functions.add(frstr);

        gss = new JFunction(new Name("gss"), s, s);
        grs = new JFunction(new Name("grs"), s, r);
        gts = new JFunction(new Name("gts"), s, t);
        grts = new JFunction(new Name("grts"), s, r, t);
        grsts = new JFunction(new Name("grsts"), s, r, s, t);

        functions.add(gss);
        functions.add(grs);
        functions.add(gts);
        functions.add(grts);
        functions.add(grsts);

        htt = new JFunction(new Name("htt"), t, t);
        hrt = new JFunction(new Name("hrt"), t, r);
        hst = new JFunction(new Name("hst"), t, s);
        hrst = new JFunction(new Name("hrst"), t, r, s);
        hrstt = new JFunction(new Name("hrstt"), t, r, s, t);

        functions.add(htt);
        functions.add(hrt);
        functions.add(hst);
        functions.add(hrst);
        functions.add(hrstt);

        // Formula function
        pp = new JFunction(new Name("pp"), JavaDLTheory.FORMULA, JavaDLTheory.FORMULA);
        pr = new JFunction(new Name("pr"), JavaDLTheory.FORMULA, r);
        ps = new JFunction(new Name("ps"), JavaDLTheory.FORMULA, s);
        pt = new JFunction(new Name("pt"), JavaDLTheory.FORMULA, t);
        prs = new JFunction(new Name("prs"), JavaDLTheory.FORMULA, r, s);
        prt = new JFunction(new Name("prt"), JavaDLTheory.FORMULA, r, t);
        pst = new JFunction(new Name("pst"), JavaDLTheory.FORMULA, s, t);
        prst = new JFunction(new Name("prst"), JavaDLTheory.FORMULA, r, s, t);
        // pi=new Function(new Name("pi"),Sort.FORMULA,new Sort[]{});
        functions.add(pp);
        functions.add(pr);
        functions.add(ps);
        functions.add(pt);
        functions.add(prs);
        functions.add(prt);
        functions.add(pst);
        functions.add(prst);
        // functions.add(pi);

        proof = new Proof("TestTriggersSet", TacletForTests.initConfig());
        g = new Goal(new Node(proof, JavaDLSequentKit.getInstance().getEmptySequent()),
            TacletIndexKit.getKit().createTacletIndex(),
            new BuiltInRuleAppIndex(new BuiltInRuleIndex()), proof.getServices());
        proof.setRoot(g.node());
        proof.add(g);

        proof.setNamespaces(
            new NamespaceSet(variables, functions, sorts, new Namespace<>(), new Namespace<>(),
                new Namespace<>(), new Namespace<>(),
                new Namespace<>(), new Namespace<>()));

    }

    @SuppressWarnings("deprecation") // NamespaceSet ctor is deprecated
    private JTerm parseTerm(String termstr) {
        return TacletForTests.parseTerm(termstr,
            new NamespaceSet(variables, functions, sorts, new Namespace<>(), new Namespace<>(),
                new Namespace<>(),
                new Namespace<>(), new Namespace<>(), new Namespace<>()));
    }

    @Test
    public void testTrigger1() {
        String term1 = "\\forall s x;(ps(x))";
        JTerm allterm = parseTerm(term1);
        JTerm trigger1 = allterm.sub(0);
        TriggersSet ts = TriggersSet.create(allterm, proof.getServices());
        int triggerNum = ts.getAllTriggers().size();
        assertEquals(1, triggerNum);
        var trigger2 = ts.getAllTriggers().iterator().next().getTriggerTerm();
        assertEquals(trigger1, trigger2);
    }

    // --- Characterization tests ---------------------------------------------------------------
    // These pin the CURRENT trigger-set output to guard the cleanup/restructure refactor; they are
    // a behavior-preservation net, NOT a statement that the current output is ideal. Cases marked
    // "SCRUTINIZE" are deliberate-tuning candidates for the later inequality/specificity step and
    // must not be treated as desirable behavior to keep forever.

    private ImmutableSet<Trigger> triggersOf(String formula) {
        return TriggersSet.create(parseTerm(formula), proof.getServices()).getAllTriggers();
    }

    @Test
    public void existentialInnerVariableYieldsUniTrigger() {
        // forall x. exists y. prs(x,y): the existential variable is carried in the trigger; still a
        // single uni-trigger (matched two-sidedly because it contains a non-universal variable).
        final JTerm all = parseTerm("\\forall r x;(\\exists s y;(prs(x,y)))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        assertEquals(all.sub(0).sub(0), triggers.iterator().next().getTriggerTerm()); // prs(x,y)
    }

    @Test
    public void conjunctionYieldsOneTriggerPerClause() {
        // forall x. (pr(x) & pr(frr(x))): the matrix is AND-split into two clauses, each
        // contributing its own trigger.
        final JTerm all = parseTerm("\\forall r x;(pr(x) & pr(frr(x)))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(2, triggers.size());
        final Set<Term> expected = new HashSet<>();
        expected.add(all.sub(0).sub(0)); // pr(x)
        expected.add(all.sub(0).sub(1).sub(0)); // frr(x) inside pr(frr(x))
        final Set<Term> actual = new HashSet<>();
        for (Trigger tr : triggers) {
            actual.add(tr.getTriggerTerm());
        }
        assertEquals(expected, actual);
    }

    /** The trigger terms of a multi-trigger's elements. */
    private static Set<Term> elementTerms(Trigger trigger) {
        final Set<Term> terms = new HashSet<>();
        for (final Trigger element : ((MultiTrigger) trigger).elements()) {
            terms.add(element.getTriggerTerm());
        }
        return terms;
    }

    @Test
    public void elementsWithDisjointVariablesYieldOneMultiTrigger() {
        // forall x. forall y. (pr(x) | ps(y)): neither literal covers both clause variables, so
        // each is an element, and their only cover is the pair.
        final JTerm all = parseTerm("\\forall r x;(\\forall s y;(pr(x) | ps(y)))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        final Trigger multi = triggers.iterator().next();
        assertTrue(multi instanceof MultiTrigger, "the one trigger is the covering pair");
        final JTerm clause = all.sub(0).sub(0);
        final Set<Term> expected = new HashSet<>();
        expected.add(clause.sub(0)); // pr(x)
        expected.add(clause.sub(1)); // ps(y)
        assertEquals(expected, elementTerms(multi));
    }

    @Test
    public void aLiteralCoveringAllVariablesSuppressesTheCoverSearch() {
        // forall x. forall y. (pr(x) | prs(x,y)): prs(x,y) covers both variables and is a
        // uni-trigger; pr(x) alone covers nothing further, so no multi-trigger arises.
        final JTerm all = parseTerm("\\forall r x;(\\forall s y;(pr(x) | prs(x,y)))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        final Trigger uni = triggers.iterator().next();
        assertFalse(uni instanceof MultiTrigger, "the covering literal is a plain uni-trigger");
        assertEquals(all.sub(0).sub(0).sub(1), uni.getTriggerTerm()); // prs(x,y)
    }

    @Test
    public void overlappingElementsYieldEveryMinimalCover() {
        // forall x,y,z. (prs(x,y) | pst(y,z) | prt(x,z)): each pair of literals covers all three
        // variables and no literal is redundant in its pair, so the three pairs are exactly the
        // minimal covers; the triple is not minimal and must not appear.
        final JTerm all = parseTerm(
            "\\forall r x;(\\forall s y;(\\forall t z;(prs(x,y) | pst(y,z) | prt(x,z))))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(3, triggers.size());
        for (final Trigger trigger : triggers) {
            assertTrue(trigger instanceof MultiTrigger, "every cover is a pair of elements");
            assertEquals(2, elementTerms(trigger).size(), "minimal covers have two elements");
        }
    }

    @Test
    public void bodyWithoutOuterVariableHasNoTriggers() {
        // forall x. forall y. ps(y): no literal mentions the OUTER variable x, so the
        // first-variable
        // requirement rejects every candidate -> no triggers at all. (Refactor-fragile invariant.)
        final ImmutableSet<Trigger> triggers = triggersOf("\\forall r x;(\\forall s y;(ps(y)))");
        assertEquals(0, triggers.size());
    }

    @Test
    public void negatedGuardLiteralTriggersFromGuard() {
        // The canonical quantifier shape forall x. (!guard | post) == (guard -> post): the NOT
        // is stripped, so triggers come from BOTH the guard and the post (here frr(x) and pr(x)).
        final JTerm all = parseTerm("\\forall r x;(!pr(frr(x)) | pr(x))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(2, triggers.size());
        final Set<Term> expected = new HashSet<>();
        expected.add(all.sub(0).sub(0).sub(0).sub(0)); // frr(x), inside !pr(frr(x))
        expected.add(all.sub(0).sub(1)); // pr(x)
        final Set<Term> actual = new HashSet<>();
        for (Trigger tr : triggers) {
            assertTrue(tr instanceof UniTrigger);
            actual.add(tr.getTriggerTerm());
        }
        assertEquals(expected, actual);
    }

    @Test
    public void negatedLiteralParticipatesInMultiTrigger() {
        // forall x,y. (!pr(x) | ps(y)): the negated guard (covering only x) joins ps(y) in one
        // multi-trigger; the clause term keeps the negation, the matched element strips it.
        final ImmutableSet<Trigger> triggers =
            triggersOf("\\forall r x;(\\forall s y;(!pr(x) | ps(y)))");
        assertEquals(1, triggers.size());
        assertTrue(triggers.iterator().next() instanceof MultiTrigger);
    }

    @Test
    public void uniTriggerDescendsPastPredicate() {
        // pr(frr(x)) -> the term argument frr(x), not the predicate literal.
        final JTerm all = parseTerm("\\forall r x;(pr(frr(x)))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        assertEquals(all.sub(0).sub(0), triggers.iterator().next().getTriggerTerm()); // frr(x)
    }

    @Test
    public void uniTriggerPicksInnermostSubterm() {
        // pr(frr(f2rr(x))) -> f2rr(x): descends to the INNERMOST subterm still containing the bound
        // variable, i.e. a very general trigger. SCRUTINIZE (over-general -> excess instantiation).
        final JTerm all = parseTerm("\\forall r x;(pr(frr(f2rr(x))))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        assertEquals(all.sub(0).sub(0).sub(0), triggers.iterator().next().getTriggerTerm()); // f2rr(x)
    }

    @Test
    public void sequenceReadWithCompoundIndexIsRegisteredWithItsIndex() {
        // forall int t. seqGet<int>(b, k + t) = seqGet<int>(a, m + t): the triggers are the two
        // sums and the two reads around them, see SequenceTheorySupport.
        final Services services = proof.getServices();
        final TermBuilder tb = services.getTermBuilder();
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        final Sort seqSort = services.getTypeConverter().getSeqLDT().targetSort();
        final JTerm a = tb.func(new JFunction(new Name("seq_a"), seqSort, new Sort[0]));
        final JTerm b = tb.func(new JFunction(new Name("seq_b"), seqSort, new Sort[0]));
        final JTerm k = tb.func(new JFunction(new Name("int_k"), intSort, new Sort[0]));
        final JTerm m = tb.func(new JFunction(new Name("int_m"), intSort, new Sort[0]));
        final LogicVariable t = new LogicVariable(new Name("t"), intSort);
        final JTerm readB = tb.seqGet(intSort, b, tb.add(k, tb.var(t)));
        final JTerm readA = tb.seqGet(intSort, a, tb.add(m, tb.var(t)));
        final JTerm all = tb.all(t, tb.equals(readB, readA));
        final Set<Term> expected = Set.of(readB.sub(1), readB, readA.sub(1), readA);
        final Set<Term> actual = new HashSet<>();
        for (final Trigger trigger : TriggersSet.create(all, services).getAllTriggers()) {
            actual.add(trigger.getTriggerTerm());
        }
        assertEquals(expected, actual);
    }

    @Test
    public void heapOfAReadBelowATriggerIsGeneralized() {
        // forall int t. seqGet<int>(s, idx[t]) = seqGet<int>(u, t): the array read idx[t] is a
        // trigger and, in the index position of seqGet, keeps the search going, so the sequence
        // read is a trigger too. The heap support frees the heap of idx[t] in both: as the
        // read's own variant and inside the sequence read, without the sequence support knowing
        // about heaps. The taclet test services declare no arr function, so the services of a
        // loaded problem are used.
        final Services services = HelperClassForTests.createServices();
        final TermBuilder tb = services.getTermBuilder();
        final HeapLDT heapLDT = Objects.requireNonNull(services.getTypeConverter().getHeapLDT(),
            "the JavaDL heap theory must be registered");
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        final Sort seqSort = services.getTypeConverter().getSeqLDT().targetSort();
        final Sort intArray = ArraySort.getArraySort(intSort, services.getJavaInfo().objectSort(),
            services.getJavaInfo().cloneableSort(), services.getJavaInfo().serializableSort());
        final JTerm idx = tb.func(new JFunction(new Name("arr_idx"), intArray, new Sort[0]));
        final JTerm heap =
            tb.func(new JFunction(new Name("heap_h"), heapLDT.targetSort(), new Sort[0]));
        final JTerm s = tb.func(new JFunction(new Name("seq_s"), seqSort, new Sort[0]));
        final JTerm u = tb.func(new JFunction(new Name("seq_u"), seqSort, new Sort[0]));
        final LogicVariable t = new LogicVariable(new Name("t"), intSort);
        final JTerm indexRead = tb.select(intSort, heap, idx, tb.arr(tb.var(t)));
        final JTerm read = tb.seqGet(intSort, s, indexRead);
        final JTerm all = tb.all(t, tb.equals(read, tb.seqGet(intSort, u, tb.var(t))));
        final List<Term> derived = new ArrayList<>();
        for (final Trigger trigger : TriggersSet.create(all, services).getAllTriggers()) {
            if (trigger.isTheoryProvided()) {
                derived.add(trigger.getTriggerTerm());
            }
        }
        assertEquals(2, derived.size(), "the index read and the sequence read get a variant");
        for (final Term variant : derived) {
            final JTerm freedRead = (JTerm) (variant.op() == read.op() ? variant.sub(1) : variant);
            assertEquals(indexRead.op(), freedRead.op());
            assertTrue(freedRead.sub(0).op() instanceof Metavariable, "its heap is free");
            assertEquals(indexRead.sub(1), freedRead.sub(1));
            assertEquals(indexRead.sub(2), freedRead.sub(2));
        }
    }

    @Test
    public void heapOfAGroundReadStaysInTheTrigger() {
        // forall int t. seqGet<int>(select(heap, o, f), t) = seqGet<int>(s, t): the field read
        // carries no quantified variable; it names a value of the trigger and keeps its heap, so
        // no theory-provided trigger is derived.
        final Services services = proof.getServices();
        final TermBuilder tb = services.getTermBuilder();
        final HeapLDT heapLDT = Objects.requireNonNull(services.getTypeConverter().getHeapLDT(),
            "the JavaDL heap theory must be registered");
        final Sort intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        final Sort seqSort = services.getTypeConverter().getSeqLDT().targetSort();
        final JTerm o = tb.func(
            new JFunction(new Name("obj_o"), services.getJavaInfo().objectSort(), new Sort[0]));
        final JTerm f =
            tb.func(new JFunction(new Name("field_f"), heapLDT.getFieldSort(), new Sort[0]));
        final JTerm heap =
            tb.func(new JFunction(new Name("heap_h"), heapLDT.targetSort(), new Sort[0]));
        final JTerm s = tb.func(new JFunction(new Name("seq_s"), seqSort, new Sort[0]));
        final LogicVariable t = new LogicVariable(new Name("t"), intSort);
        final JTerm read = tb.seqGet(intSort, tb.select(seqSort, heap, o, f), tb.var(t));
        final JTerm all = tb.all(t, tb.equals(read, tb.seqGet(intSort, s, tb.var(t))));
        for (final Trigger trigger : TriggersSet.create(all, services).getAllTriggers()) {
            assertFalse(trigger.isTheoryProvided(), "no variant for a ground read");
        }
    }

    @Test
    public void fullCoverUniTriggerPreferredOverElements() {
        // prs(x,y) covers both clause variables -> single uni-trigger; partial pr(x) is dropped.
        final JTerm all = parseTerm("\\forall r x;(\\forall s y;(prs(x,y) | pr(x)))");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        final Trigger only = triggers.iterator().next();
        assertTrue(only instanceof UniTrigger);
        assertEquals(all.sub(0).sub(0).sub(0), only.getTriggerTerm()); // prs(x,y)
    }

    @Test
    public void multiTriggerAcrossLiterals() {
        // pr(x) | ps(y): neither literal covers {x,y} -> one multi-trigger over the clause.
        final ImmutableSet<Trigger> triggers =
            triggersOf("\\forall r x;(\\forall s y;(pr(x) | ps(y)))");
        assertEquals(1, triggers.size());
        assertTrue(triggers.iterator().next() instanceof MultiTrigger);
    }

    @Test
    public void multiTriggerPowersetEnumeratesCoveringCombinations() {
        // pr(x) | pr(frr(x)) | ps(y): the two x-elements {pr(x), frr(x)} each combine with ps(y)
        // into TWO minimal covering multi-triggers (supersets pruned). Pins the powerset
        // cardinality
        // so the restructure step must preserve it.
        final ImmutableSet<Trigger> triggers =
            triggersOf("\\forall r x;(\\forall s y;(pr(x) | pr(frr(x)) | ps(y)))");
        assertEquals(2, triggers.size());
        for (Trigger tr : triggers) {
            assertTrue(tr instanceof MultiTrigger);
        }
    }

    @Test
    public void equalityExcludedButSubtermStillTriggers() {
        // frr(x) = r_a: the equality op is excluded (isAcceptableTrigger), but subterm frr(x) still
        // triggers. Pins the equality handling, relevant to the later inequality knob. SCRUTINIZE.
        final JTerm all = parseTerm("\\forall r x;(frr(x) = r_a)");
        final ImmutableSet<Trigger> triggers =
            TriggersSet.create(all, proof.getServices()).getAllTriggers();
        assertEquals(1, triggers.size());
        assertEquals(all.sub(0).sub(0), triggers.iterator().next().getTriggerTerm()); // frr(x)
    }

    @Test
    @Disabled("See Issues #1499")
    public void testTrigger2() {
        String term1 = "\\forall r x;(frr(x)=frr(frr(x)))";
        JTerm allterm = parseTerm(term1);
        JTerm trigger1 = allterm.sub(0).sub(1);
        TriggersSet ts = TriggersSet.create(allterm, proof.getServices());
        int triggerNum = ts.getAllTriggers().size();
        assertEquals(1, triggerNum);
        var trigger2 = ts.getAllTriggers().iterator().next().getTriggerTerm();
        assertEquals(trigger1, trigger2);
    }
}
