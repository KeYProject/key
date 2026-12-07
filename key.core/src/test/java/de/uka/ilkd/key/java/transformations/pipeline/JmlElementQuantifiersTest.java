/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.List;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.jml.expr.JmlQuantifiedExpr;
import com.github.javaparser.jml.JmlQuantifierDesugarer;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks the front-end rewrite of JMLtk element quantifiers into KeY's classic index form (see
 * JMLTK_GAPS §26): ranges become a bound filter, array domains become an index guard plus
 * array-read substitution, and {@code Iterable} domains are left untouched for the guard.
 */
class JmlElementQuantifiersTest {
    private static final String SOURCE = """
            class Domains {
                int n;
                int[] a;
                java.util.List<String> words;

                //@ invariant (\\forall int e : a; e > 0);
                //@ invariant (\\exists int i : 0..n; a[i] == 0);
                //@ invariant (\\forall String s : words; s.length() > 0);
                //@ invariant (\\forall int e : a; (\\exists int f : a; e < f));
                //@ invariant (\\sum int e : a; e) >= 0;
            }
            """;

    private static CompilationUnit parse() {
        var parser = new JavaParser(new ParserConfiguration().setProcessJml(true)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver(true))));
        return parser.parse(SOURCE).getResult().orElseThrow();
    }

    private static List<JmlQuantifiedExpr> quantifiers(CompilationUnit cu) {
        return cu.findAll(JmlQuantifiedExpr.class);
    }

    @Test
    void arrayDomainBecomesIndexGuardAndSubstitution() {
        CompilationUnit cu = parse();
        JmlElementQuantifiers.desugar(cu);

        JmlQuantifiedExpr arrayDomain = quantifiers(cu).get(0);
        assertFalse(JmlQuantifierDesugarer.isElementQuantifier(arrayDomain),
            "the array domain must have been desugared: " + arrayDomain);
        assertEquals("(\\forall int _i; 0 <= _i && _i < a.length; a[_i] > 0)",
            arrayDomain.toString());
    }

    @Test
    void rangeDomainBecomesBoundFilter() {
        CompilationUnit cu = parse();
        JmlElementQuantifiers.desugar(cu);

        JmlQuantifiedExpr rangeDomain = quantifiers(cu).get(1);
        assertFalse(JmlQuantifierDesugarer.isElementQuantifier(rangeDomain),
            "the range domain must have been desugared: " + rangeDomain);
        assertEquals("(\\exists int i; 0 <= i && i < n; a[i] == 0)", rangeDomain.toString());
    }

    @Test
    void nestedElementQuantifiersAreRewrittenInsideOut() {
        CompilationUnit cu = parse();
        JmlElementQuantifiers.desugar(cu);

        List<JmlQuantifiedExpr> quantifiers = quantifiers(cu);
        JmlQuantifiedExpr outer = quantifiers.get(3);
        JmlQuantifiedExpr inner = quantifiers.get(4);
        assertFalse(JmlQuantifierDesugarer.isElementQuantifier(outer),
            "the outer array domain must have been desugared: " + outer);
        assertFalse(JmlQuantifierDesugarer.isElementQuantifier(inner),
            "the inner array domain must have been desugared: " + inner);
        // The fresh index of the outer binding avoids the index already used by the inner one.
        assertEquals("(\\forall int __i; 0 <= __i && __i < a.length; "
            + "(\\exists int _i; 0 <= _i && _i < a.length; a[__i] < a[_i]))", outer.toString());
    }

    @Test
    void bodyThatIsTheBoundVariableItselfIsSubstituted() {
        CompilationUnit cu = parse();
        JmlElementQuantifiers.desugar(cu);

        JmlQuantifiedExpr sum = quantifiers(cu).get(5);
        assertFalse(JmlQuantifierDesugarer.isElementQuantifier(sum),
            "the sum domain must have been desugared: " + sum);
        assertEquals("(\\sum int _i; 0 <= _i && _i < a.length; (a[_i]))", sum.toString());
    }

    @Test
    void iterableDomainIsLeftForTheUnsupportedFeatureGuard() {
        CompilationUnit cu = parse();
        JmlElementQuantifiers.desugar(cu);

        JmlQuantifiedExpr iterableDomain = quantifiers(cu).get(2);
        assertTrue(JmlQuantifierDesugarer.isElementQuantifier(iterableDomain),
            "an Iterable domain has no KeY translation and must stay for the guard: "
                + iterableDomain);
    }
}
