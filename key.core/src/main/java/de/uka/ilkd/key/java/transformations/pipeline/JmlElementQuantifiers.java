/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.ArrayList;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.expr.EnclosedExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.jml.expr.JmlQuantifiedExpr;
import com.github.javaparser.ast.jml.expr.JmlQuantifiedVariable;
import com.github.javaparser.jml.JmlQuantifierDesugarer;

/**
 * Rewrites JMLtk element-domain quantifiers into KeY's classic index form (JMLTK_GAPS §26):
 * <pre>{@code
 * (\binder int x : lo..hi; F…)  =>  (\binder int x; lo <= x && x < hi; F…)
 * (\binder T x : a; F…)         =>  (\binder int _i; 0 <= _i && _i < a.length; F[x := a[_i]])
 * }</pre>
 * The rewrite reuses jmltk's {@link JmlQuantifierDesugarer}, the implementation the JMLtk tool
 * backends use as well. It has to run before {@link JmlUnsupportedFeatureChecker}, so that
 * supported domains are translated and only genuinely untranslatable ones ({@code Iterable}
 * domains and domains whose type cannot be resolved) are reported.
 * <p>
 * The walk is post-order so that nested quantifiers are rewritten in place before an enclosing
 * quantifier is cloned by its rewrite.
 */
public final class JmlElementQuantifiers {

    private JmlElementQuantifiers() {
    }

    /**
     * Rewrites every element-domain quantifier below {@code node} into KeY's classic index form.
     *
     * @param node the AST subtree to rewrite
     */
    public static void desugar(Node node) {
        for (Node child : new ArrayList<>(node.getChildNodes())) {
            desugar(child);
        }
        if (node instanceof JmlQuantifiedExpr quantifier) {
            wrapBareBoundVariableBodies(quantifier);
            JmlQuantifierDesugarer.desugar(quantifier)
                    .ifPresent(desugared -> quantifier.replace(desugared));
        }
    }

    /**
     * JMLtk's desugarer substitutes the bound variable only in <em>descendants</em> of a
     * quantifier expression, so a body that is exactly the bound variable
     * ({@code (\sum int e : a; e)}) keeps the out-of-scope name and fails later in KeY's
     * translation. Wrapping such a body in parentheses makes the variable a descendant and the
     * upstream rewrite works unchanged; the extra parentheses are semantically neutral.
     *
     * @param quantifier the element quantifier about to be desugared
     */
    private static void wrapBareBoundVariableBodies(JmlQuantifiedExpr quantifier) {
        if (quantifier.getVariables().size() != 1
                || !(quantifier.getVariables().get(0) instanceof JmlQuantifiedVariable variable)) {
            return;
        }
        String name = variable.getNameAsString();
        for (Expression expression : new ArrayList<>(quantifier.getExpressions())) {
            if (expression instanceof NameExpr nameExpr
                    && nameExpr.getNameAsString().equals(name)) {
                nameExpr.replace(new EnclosedExpr(nameExpr.clone()));
            }
        }
    }
}
