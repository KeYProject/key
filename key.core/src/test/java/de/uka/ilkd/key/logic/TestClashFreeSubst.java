/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic;

import java.io.IOException;
import java.util.Objects;
import java.util.Stack;

import de.uka.ilkd.key.java.JavaService;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.parser.AbstractTestTermParser;

import org.key_project.logic.Name;
import org.key_project.logic.Namespace;
import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

// JUnit initializes these fields per test (@BeforeEach); the Initialization Checker
// cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class TestClashFreeSubst extends AbstractTestTermParser {

    TermFactory tf;

    Services services;
    NamespaceSet nss;

    Sort srt;

    Function f, g;
    Function p, q;

    LogicVariable v, x, y, z;
    JTerm t_v, t_x, t_y, t_z;

    ProgramVariable pv0;

    @BeforeEach
    public void setUp() throws IOException {
        services = super.services;
        nss = services.getNamespaces();
        tf = services.getTermFactory();
        io = new KeyIO(services, nss);
        String sorts = "\\sorts{boolean;int;LocSet;Seq;double;float;}";
        parseDecls(sorts);
        assertNotNull(Objects.requireNonNull(nss.sorts().lookup("boolean"),
            "the boolean sort must be declared"));

        services.activateJava(null);
        JavaService r2k = services.getJavaService();
        assertNotNull(r2k);
        r2k.parseSpecialClasses();

        parseDecls("""
                \\sorts { srt; }
                \\functions {
                  srt f(srt);
                  srt g(srt,srt);
                }
                \\predicates {
                  p(srt);
                  q(srt,srt);
                }""");

        srt = lookup_sort("srt");


        f = lookup_func("f");
        g = lookup_func("g");
        p = lookup_func("p");
        q = lookup_func("q");
        pv0 = new LocationVariable(new ProgramElementName("pv0"), srt);
        nss.programVariables().add(pv0);

        // The declaration parser cannot parse LogicVariables; these
        // are normally declared in quantifiers, so we introduce them
        // ourselves!
        v = declareVar("v", srt);
        t_v = tf.createTerm(v);
        x = declareVar("x", srt);
        t_x = tf.createTerm(x);
        y = declareVar("y", srt);
        t_y = tf.createTerm(y);
        z = declareVar("z", srt);
        t_z = tf.createTerm(z);
    }

    public Sort lookup_sort(String name) {
        Sort s = nss.sorts().lookup(new Name(name));
        if (s == null) {
            throw new RuntimeException("Sort named " + name + " not found");
        }
        return s;
    }

    public Function lookup_func(String name) {
        Function f = nss.functions().lookup(new Name(name));
        if (f == null) {
            throw new RuntimeException("Function named " + name + " not found");
        }
        return f;
    }

    public LogicVariable declareVar(String name, Sort sort) {
        LogicVariable v = new LogicVariable(new Name(name), sort);
        nss.variables().add(v);
        return v;
    }


    /**
     * transform sequences all x. all y. ... bla to all x,y... . bla). no rulevars, no javaBlocks.
     */
    private JTerm toMulti(JTerm t) {
        ToMultiVisitor v = new ToMultiVisitor();
        t.execPostOrder(v);
        return v.getResult();
    }

    private class ToMultiVisitor implements DefaultVisitor {
        private final Stack<JTerm> subStack;

        ToMultiVisitor() {
            subStack = new Stack<>();
        }

        // the normalized terms deliberately carry no attributes, hence the null argument
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        public void visit(final Term p_visited) {
            final JTerm visited = (JTerm) p_visited;
            Operator op = visited.op();
            int arity = visited.arity();
            if (op == Quantifier.ALL) {
                JTerm top = subStack.peek();
                if (top.op() == Quantifier.ALL) {
                    QuantifiableVariable[] bv =
                        new QuantifiableVariable[visited.varsBoundHere(0).size()
                                + top.varsBoundHere(0).size()];
                    for (int i = 0; i < visited.varsBoundHere(0).size(); i++) {
                        bv[i] = visited.varsBoundHere(0).get(i);
                    }
                    for (int i = 0; i < top.varsBoundHere(0).size(); i++) {
                        bv[visited.varsBoundHere(0).size() + i] = top.varsBoundHere(0).get(i);
                    }
                    subStack.pop();
                    subStack.push(tb.all(
                        ImmutableList.of(bv), top.sub(0)));
                    return;
                }
            }
            JTerm[] sub = new JTerm[arity];
            for (int i = arity - 1; i >= 0; i--) {
                sub[i] = subStack.pop();
            }
            subStack.push(tf.createTerm(op, sub, visited.boundVars(), null));
        }

        JTerm getResult() {
            return subStack.pop();
        }
    }

    // Test Cases

    @Test
    public void testSubst() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("g(v,x)");
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        assertEquals(parseTerm("g(f(x),x)"), cfs.apply(t), "substitution");
    }

    @Test
    public void testSubstWary() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("q(v,x)");
        WaryClashFreeSubst cfs = new WaryClashFreeSubst(v, s, services.getTermBuilder());
        assertEquals(parseTerm("q(f(x),x)"), cfs.apply(t), "substitution");
    }

    @Test
    public void testShare() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("g(v,f(x))");
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        assertSame(t.sub(1), cfs.apply(t).sub(1), "share unchanged subterms");
    }

    @Test
    public void testShareWary() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("q(v,f(x))");
        WaryClashFreeSubst cfs = new WaryClashFreeSubst(v, s, services.getTermBuilder());
        assertSame(t.sub(1), cfs.apply(t).sub(1), "share unchanged subterms");
    }

    /*
     * public void testShareBound() { Term s = parseTerm("f(x)"); Term t =
     * parseTerm("g(v,eps v.q(x,v))"); ClashFreeSubst cfs = new ClashFreeSubst(v,s);
     * assertSame("sharing with bound variables", t.sub(1), cfs.apply(t).sub(1)); }
     *
     * public void testShareAll() { Term s = parseTerm("f(x)"); Term t =
     * parseTerm("eps x.g(x,eps v.q(x,v))"); ClashFreeSubst cfs = new ClashFreeSubst(v,s);
     * assertSame("sharing whole term despite clash", t, cfs.apply(t)); }
     */

    @Test
    public void testClash() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("\\exists x; q(x,v)");
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        JTerm res = cfs.apply(t);
        QuantifiableVariable x1 = res.varsBoundHere(0).get(0);
        Namespace<QuantifiableVariable> ns = new Namespace<>(nss.variables());
        ns.add(x1);
        nss.setVariables(ns);
        assertEquals(parseTerm("\\exists x1; q(x1,f(x))"), res, "clash resolution");
        nss.setVariables(
            Objects.requireNonNull(nss.variables().parent(), "extended by the test above"));
    }

    @Test
    public void testSubstInSubstTerm() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("{\\subst y; f(v)}g(y,v)");
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        assertEquals(parseTerm("{\\subst y; f(f(x))}g(y,f(x))"), cfs.apply(t),
            "substitute into substitution term");
    }

    @Test
    public void testClashInSubstTerm() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = parseTerm("{\\subst x; f(v)}g(x,v)");
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        JTerm res = cfs.apply(t);
        QuantifiableVariable x1 = res.varsBoundHere(1).get(0);
        Namespace<QuantifiableVariable> ns = new Namespace<>(nss.variables());
        ns.add(x1);
        nss.setVariables(ns);
        assertEquals(parseTerm("{\\subst x1; f(f(x))}g(x1,f(x))"), res,
            "clash resolution in substitution term");
        nss.setVariables(
            Objects.requireNonNull(nss.variables().parent(), "extended by the test above"));
    }


    @Test
    public void testMultiSubst() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = toMulti(parseFma("\\forall y; \\forall z; q(y,g(v,z))"));
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        assertEquals(toMulti(parseFma("\\forall y; \\forall z; q(y,g(f(x),z))")), cfs.apply(t),
            "substitution on multi");
    }

    private JTerm parseFma(String s) throws Exception {
        return parseTerm(s);
    }

    @Test
    public void testMultiShareBound() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = toMulti(parseFma("\\forall y; \\forall v; \\forall z; q(y,g(v,z))"));
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        assertSame(cfs.apply(t), t, "sharing on multi");
    }

    // disabled. multi vars at quantifier currently not supported by
    // KeY and feature of data structures suppressed by TermFactory. /AR 040420
    @Test
    @Disabled
    public void xtestMultiClash() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = toMulti(parseFma("\\forall y; \\forall x; \\forall z; q(g(x,y),g(v,z))"));
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        JTerm res = cfs.apply(t);
        QuantifiableVariable x1 = res.varsBoundHere(0).get(1);
        Namespace<QuantifiableVariable> ns = new Namespace<>(nss.variables());
        ns.add(x1);
        nss.setVariables(ns);
        assertEquals(
            toMulti(parseTerm("\\forall y; \\forall x1; \\forall z; q(g(x1,y),g(f(x),z))")), res,
            "clash resolution in multi term");
        nss.setVariables(
            Objects.requireNonNull(nss.variables().parent(), "extended by the test above"));
    }

    // disabled. multi vars at quantifier currently not supported by
    // KeY and feature of data structures suppressed by TermFactory. /AR 040420
    @Test
    @Disabled
    public void xtestMultiClash1() throws Exception {
        JTerm s = parseTerm("f(x)");
        JTerm t = toMulti(parseFma("\\forall y; \\forall x;\\forall z; q(g(x,y),g(v,z))"));
        ClashFreeSubst cfs = new ClashFreeSubst(v, s, services.getTermBuilder());
        JTerm res = cfs.apply(t);
        QuantifiableVariable x1 = res.varsBoundHere(0).get(2);
        Namespace<QuantifiableVariable> ns = new Namespace<>(nss.variables());
        ns.add(x1);
        nss.setVariables(ns);
        assertEquals(toMulti(parseTerm("q(g(x1,y),g(f(x),z))")), res.sub(0),
            "clash resolution in multi term");
        nss.setVariables(
            Objects.requireNonNull(nss.variables().parent(), "extended by the test above"));
    }


    @Test
    public void testWary0() throws Exception {
        JTerm s = parseTerm("f(pv0)");
        JTerm t = parseTerm("q(v,x)");
        WaryClashFreeSubst cfs = new WaryClashFreeSubst(v, s, services.getTermBuilder());
        assertEquals(parseTerm("q(f(pv0),x)"), cfs.apply(t), "substitution");
    }

    @Test
    public void testWary1() throws Exception {
        JTerm s = parseTerm("f(pv0)");
        JTerm t = parseTerm("q(v,x) & {pv0:=v}q(x,x)");
        WaryClashFreeSubst cfs = new WaryClashFreeSubst(v, s, services.getTermBuilder());
        assertEquals(parseTerm("q(f(pv0),x) & {pv0:=f(pv0)}q(x,x)"), cfs.apply(t), "substitution");
    }

    @Test
    public void testWary2() throws Exception {
        JTerm s = parseTerm("f(pv0)");
        JTerm t = parseTerm("q(v,x) & {pv0:=v}q(x,v)");
        WaryClashFreeSubst cfs = new WaryClashFreeSubst(v, s, services.getTermBuilder());
        JTerm res = cfs.apply(t);
        QuantifiableVariable x1 = res.varsBoundHere(1).get(0);
        Namespace<QuantifiableVariable> ns = new Namespace<>(nss.variables());
        ns.add(x1);
        nss.setVariables(ns);
        assertEquals(parseTerm("{\\subst " + x1.name()
            + "; f(pv0)} ( q(f(pv0),x) & {pv0:=f(pv0)}q(x," + x1.name() + ") )"),
            cfs.apply(t),
            "substitution");
        nss.setVariables(
            Objects.requireNonNull(nss.variables().parent(), "extended by the test above"));
    }
}
