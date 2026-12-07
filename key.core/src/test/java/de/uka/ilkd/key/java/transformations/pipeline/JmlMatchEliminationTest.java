/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.List;

import de.uka.ilkd.key.speclang.jml.translation.JmlDatatypes;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.jml.clauses.JmlClause;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;

/**
 * Locks the elimination of JML {@code \match} expressions and constructor selectors into the
 * conditional-expression form that KeY's JML grammar understands (JMLTK_GAPS §28).
 */
class JmlMatchEliminationTest {

    private static CompilationUnit parse(String source) {
        return new JavaParser(new ParserConfiguration().setProcessJml(true)).parse(source)
                .getResult().orElseThrow();
    }

    private static String eliminate(CompilationUnit cu) {
        JmlMatchElimination.eliminate(cu,
            JmlDatatypes.constructorSelectors(JmlDatatypes.collect(List.of(cu))));
        assertFalse(cu.findAll(com.github.javaparser.ast.jml.expr.JmlMatchExpr.class).iterator()
                .hasNext(),
            "no \\match may survive the elimination");
        return cu.findAll(JmlClause.class).stream().map(Object::toString)
                .filter(
                    text -> text.contains("succ") || text.contains("zero") || text.contains("?"))
                .findFirst().orElseThrow().strip();
    }

    @Test
    void constructorPatternBecomesConditional() {
        CompilationUnit cu = parse(
            """
                    class A {
                        /*@ \\datatype Nat { zero(); succ(Nat pred); }; @*/
                        //@ ensures \\match succ(zero()) { case zero() => false; case succ(p) => true; };
                        void m() {}
                    }
                    """);

        assertEquals(
            "ensures ((succ(zero()) == zero()) ? (false) : (true));", eliminate(cu));
    }

    @Test
    void nestedPatternBindsSelectors() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat { zero(); succ(Nat pred); }; @*/
                    //@ ensures \\match succ(succ(zero())) {
                    //@   case zero() => false;
                    //@   case succ(inner) => inner == zero();
                    //@ };
                    void m() {}
                }
                """);

        String text = eliminate(cu);
        assertEquals(
            "ensures ((succ(succ(zero())) == zero()) ? (false) : (pred(succ(succ(zero()))) == zero()));",
            text);
    }

    @Test
    void selectorSyntaxIsRewrittenToFunctionCall() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat { zero(); succ(Nat pred); }; @*/
                    //@ ensures succ(zero()).pred == zero();
                    void m() {}
                }
                """);

        eliminate(cu);
        String printed = cu.findAll(JmlClause.class).stream().map(Object::toString)
                .filter(t -> t.contains("zero")).findFirst().orElseThrow().strip();
        assertEquals("ensures pred(succ(zero())) == zero();", printed);
    }
}
