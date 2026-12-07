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
    void parametricDatatypeIsRejectedLoudly() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype List<A> { nil(); cons(A head, List<A> tail); }; @*/
                }
                """);

        IllegalArgumentException ex = assertThrows(IllegalArgumentException.class,
            () -> JmlDatatypes.collect(List.of(cu)));
        assertTrue(ex.getMessage().contains("parametric datatype"),
            "unexpected message: " + ex.getMessage());
    }

    @Test
    void datatypeFunctionsAreRejectedLoudly() {
        CompilationUnit cu = parse("""
                class A {
                    /*@ \\datatype Nat {
                      @   zero();
                      @   succ(Nat pred);
                      @   int length(Nat n) = 0;
                      @ };
                      @*/
                }
                """);

        IllegalArgumentException ex = assertThrows(IllegalArgumentException.class,
            () -> JmlDatatypes.collect(List.of(cu)));
        assertTrue(ex.getMessage().contains("datatype functions"),
            "unexpected message: " + ex.getMessage());
    }
}
