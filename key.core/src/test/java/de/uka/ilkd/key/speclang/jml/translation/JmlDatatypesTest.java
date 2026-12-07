/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.translation;

import java.util.List;
import java.util.Map;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks the lowering of JML {@code \datatype} declarations onto KeY's datatype declarations
 * (JMLTK_GAPS §28).
 */
class JmlDatatypesTest {

    private static CompilationUnit parse(String source) {
        return new JavaParser(new ParserConfiguration().setProcessJml(true)).parse(source)
                .getResult().orElseThrow();
    }

    @Test
    void rendersKeYDatatypeDeclaration() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat { zero(); succ(Nat pred); }; @*/
                }
                """);

        List<JmlDatatypes.Datatype> datatypes = JmlDatatypes.collect(List.of(cu));

        assertEquals(1, datatypes.size());
        assertEquals("\\datatypes {\nNat = zero | succ(Nat pred);\n}\n",
            JmlDatatypes.toKeyDeclarations(datatypes));
        Map<String, List<String>> selectors = JmlDatatypes.constructorSelectors(datatypes);
        assertEquals(List.of(), selectors.get("zero"));
        assertEquals(List.of("pred"), selectors.get("succ"));
    }

    @Test
    void primitiveArgumentsKeepTheirSort() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Tree { leaf(); node(Tree left, int value, Tree right); }; @*/
                }
                """);

        assertEquals(
            "\\datatypes {\nTree = leaf | node(Tree left, int value, Tree right);\n}\n",
            JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu))));
    }

    @Test
    void datatypeFromAnotherCompilationUnitIsUsable() {
        CompilationUnit nat = parse("""
                class NatHolder {
                    /*@ \\datatype Nat {
                      @   zero();
                      @   succ(Nat pred);
                      @ };
                      @*/
                }
                """);
        CompilationUnit user = parse("""
                class User {
                    /*@ \\datatype Tree {
                      @   leaf();
                      @   node(Nat value, Tree left, Tree right);
                      @ };
                      @*/
                }
                """);

        String text = JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(nat, user)));

        assertTrue(text.contains("Tree = leaf | node(Nat value, Tree left, Tree right);"), text);
        assertTrue(text.contains("Nat = zero | succ(Nat pred);"), text);
    }

    @Test
    void parametricDatatypeIsMonomorphisedForItsOnlyInstantiation() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype List<A> {
                      @   nil();
                      @   cons(A head, List<A> tail);
                      @   int length(List<A> xs);
                      @ };
                      @*/
                    /*@ requires (\\forall List<Integer> xs; length(xs) == 0); @*/
                    void m() {}
                }
                """);

        String text = JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu)));

        assertEquals("""
                \\datatypes {
                List = nil | cons(int head, List tail);
                }
                \\functions {
                int length(List);
                }
                """, text);
    }

    @Test
    void typeArgumentsAreDroppedFromJmlTypeNodes() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype List<A> { nil(); cons(A head, List<A> tail); }; @*/
                    /*@ requires (\\forall List<Integer> xs; xs == nil()); @*/
                    void m() {}
                }
                """);

        List<JmlDatatypes.Datatype> datatypes = JmlDatatypes.collect(List.of(cu));
        JmlDatatypes.dropTypeArguments(List.of(cu), datatypes);

        var quantifier = cu.findFirst(com.github.javaparser.ast.jml.expr.JmlQuantifiedExpr.class)
                .orElseThrow();
        assertTrue(quantifier.toString().contains("\\forall List xs"), quantifier.toString());
    }

    @Test
    void ambiguousInstantiationIsRejectedLoudly() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype List<A> { nil(); cons(A head, List<A> tail); }; @*/
                    /*@ requires (\\forall List<Integer> xs; xs == nil());
                      @ requires (\\forall List<Boolean> bs; bs == nil());
                      @*/
                    void m() {}
                }
                """);

        IllegalArgumentException ex = assertThrows(IllegalArgumentException.class,
            () -> JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu))));
        assertTrue(ex.getMessage().contains("different type arguments"),
            "unexpected message: " + ex.getMessage());
    }

    @Test
    void nonLogicTypeArgumentIsRejectedLoudly() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype List<A> { nil(); cons(A head, List<A> tail); }; @*/
                    /*@ requires (\\forall List<String> xs; xs == nil()); @*/
                    void m() {}
                }
                """);

        IllegalArgumentException ex = assertThrows(IllegalArgumentException.class,
            () -> JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu))));
        assertTrue(ex.getMessage().contains("cannot be instantiated with type 'String'"),
            "unexpected message: " + ex.getMessage());
    }

    @Test
    void uninstantiatedParametricDatatypeIsNotDeclared() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype List<A> { nil(); cons(A head, List<A> tail); }; @*/
                }
                """);

        assertEquals("", JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu))));
    }

    @Test
    void datatypeFunctionsAndEquationsBecomeFunctionsAndAxioms() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat {
                      @   zero();
                      @   succ(Nat pred);
                      @   int len(Nat n);
                      @   len(zero()) = 0;
                      @   len(succ(p)) = 1 + len(p);
                      @ };
                      @*/
                }
                """);

        String text = JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu)));

        assertEquals("""
                \\datatypes {
                Nat = zero | succ(Nat pred);
                }
                \\functions {
                int len(Nat);
                }
                \\axioms {
                  \\lemma Nat_len_1 { len(zero()) = 0 };
                  \\lemma Nat_len_2 { \\forall Nat p; len(succ(p)) = (1 + len(p)) };
                }
                """, text);
    }

    @Test
    void matchAndEqualityInFunctionBodiesAreRenderedAsKeyTerms() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat {
                      @   zero();
                      @   succ(Nat pred);
                      @   int len(Nat n);
                      @   len(zero()) = 0;
                      @   len(succ(p)) = 1 + len(p);
                      @   boolean isZero(Nat n) = n == zero();
                      @   int predLen(Nat n) =
                      @     \\match n { case zero() => 0; case succ(p) => len(p); };
                      @ };
                      @*/
                }
                """);

        String text = JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu)));

        assertTrue(text.contains("isZero(n) = (n = zero())"), text);
        assertTrue(text.contains("predLen(n) = (\\if ("), text);
        assertTrue(text.contains("\\else (") && text.contains("len(pred(n))"), text);
        assertFalse(text.contains("\\match"), text);
    }

    @Test
    void definitionalFunctionBodyBecomesAnAxiom() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat {
                      @   zero();
                      @   succ(Nat pred);
                      @   int one(Nat unused) = 1;
                      @ };
                      @*/
                }
                """);

        String text = JmlDatatypes.toKeyDeclarations(JmlDatatypes.collect(List.of(cu)));
        assertTrue(text.contains("\\functions {\nint one(Nat);\n}"), text);
        assertTrue(text.contains("\\forall Nat unused; one(unused) = 1 }"), text);
    }
}
