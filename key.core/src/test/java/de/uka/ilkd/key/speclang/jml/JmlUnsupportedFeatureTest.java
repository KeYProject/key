/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.transformations.pipeline.JmlUnsupportedFeatureChecker;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.util.HelperClassForTests;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.jml.expr.JmlMatchExpr;
import com.github.javaparser.ast.jml.stmt.JmlRefiningStmt;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks that JMLtk constructs without a KeY translation are rejected with an explicit diagnostic
 * instead of being silently dropped or changing the program semantics (see JMLTK_GAPS §27).
 */
class JmlUnsupportedFeatureTest {
    private static Path fixture(String name) {
        return HelperClassForTests.TESTCASE_DIRECTORY.resolve("jmltkfeatures/" + name + ".java");
    }

    private static String messageChain(Throwable t) {
        StringBuilder sb = new StringBuilder();
        for (Throwable c = t; c != null; c = c.getCause()) {
            sb.append(c.getClass().getSimpleName()).append(": ").append(c.getMessage())
                    .append('\n');
        }
        return sb.toString();
    }

    @ParameterizedTest(name = "{0}")
    @CsvSource({
        "datatype/UnsupportedDatatype, JML \\datatype declarations are not supported",
        "lemma/UnsupportedLemma, JML \\lemma declarations are not supported",
        "modelclass/UnsupportedModelClass, JML model classes are not supported",
        "constraint/UnsupportedConstraint, JML class constraint clauses are not supported",
        "iterablequantifier/UnsupportedIterableQuantifier, only range (lo..hi) and array domains are supported"
    })
    void unsupportedConstructFailsLoudly(String fixture, String expectedPhrase) {
        ProblemLoaderException ex = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(fixture(fixture)));

        assertTrue(messageChain(ex).contains(expectedPhrase),
            "expected a diagnostic containing '" + expectedPhrase + "', but got:\n"
                + messageChain(ex));
    }

    @Test
    void matchExpressionIsRejectedByTheFeatureGuard() {
        var parser = new JavaParser(new ParserConfiguration().setProcessJml(true));
        var cu = parser.parse("""
                class A {
                    /*@ \\datatype Truth { yes(); no(); }; @*/
                    //@ ensures \\match yes() { case yes() => true; case no() => false; };
                    void m() {}
                }
                """).getResult().orElseThrow();
        JmlMatchExpr match = cu.findFirst(JmlMatchExpr.class).orElseThrow();

        var ex = assertThrows(RuntimeException.class,
            () -> JmlUnsupportedFeatureChecker.check(match));
        assertTrue(ex.getMessage().contains("JML \\match expressions are not supported"),
            "unexpected message: " + ex.getMessage());
    }

    @Test
    void refiningBlockIsRejectedByTheFeatureGuard() {
        var parser = new JavaParser(new ParserConfiguration().setProcessJml(true));
        var cu = parser.parse("""
                class A {
                    void m() {
                        //@ refining
                        //@ ensures true;
                        //@ begin
                        ;
                        //@ end
                    }
                }
                """).getResult().orElseThrow();
        JmlRefiningStmt refining = cu.findFirst(JmlRefiningStmt.class).orElseThrow();

        var ex = assertThrows(RuntimeException.class,
            () -> JmlUnsupportedFeatureChecker.check(refining));
        assertTrue(ex.getMessage().contains("JML refining blocks are not supported"),
            "unexpected message: " + ex.getMessage());
    }
}
