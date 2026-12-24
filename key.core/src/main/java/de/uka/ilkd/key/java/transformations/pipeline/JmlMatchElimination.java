/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.ConditionalExpr;
import com.github.javaparser.ast.expr.EnclosedExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.FieldAccessExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.jml.expr.JmlConstructorPattern;
import com.github.javaparser.ast.jml.expr.JmlMatchArm;
import com.github.javaparser.ast.jml.expr.JmlMatchExpr;
import com.github.javaparser.ast.jml.expr.JmlPattern;
import com.github.javaparser.ast.jml.expr.JmlVariablePattern;
import com.github.javaparser.ast.jml.expr.JmlWildcardPattern;

/**
 * Eliminates JML {@code \match} expressions and constructor selectors before the clauses are
 * re-serialized against KeY's JML grammar, which knows neither construct (JMLTK_GAPS §28).
 * <p>
 * A {@code \match} becomes a chain of conditional expressions whose tests are constructor/matching
 * equalities and whose pattern variables are bound to selector applications:
 * <pre>{@code
 * \match s { case zero() => false; case succ(p) => true }
 *   ⇒  (s == zero() ? false : true)
 * \match s { case cons(cons(h, _), t) => h; case _ => zero() }
 *   ⇒  (s == cons(head(s), tail(s)) && head(s) == cons(head(head(s)), tail(head(s)))
 *         ? head(head(s)) : zero())
 * }</pre>
 * The final arm is used as the default branch: JMLtk validates that the match is exhaustive, so a
 * guard for the last arm is redundant. Constructor selectors are written {@code C.sel(x)} in JML
 * (JMLtk's datatype syntax) and are rewritten to the plain function call {@code sel(x)} that KeY's
 * function resolver understands.
 * <p>
 * The rewrite runs post-order, so a matched expression that is itself a match is eliminated first.
 */
public final class JmlMatchElimination {

    private JmlMatchElimination() {
    }

    /**
     * Rewrites all {@code \match} expressions and constructor selectors below {@code node}.
     *
     * @param node the AST subtree (typically a compilation unit)
     * @param constructorSelectors constructor name to selector (destructor) names
     */
    public static void eliminate(Node node, Map<String, List<String>> constructorSelectors) {
        for (Node child : new ArrayList<>(node.getChildNodes())) {
            eliminate(child, constructorSelectors);
        }
        if (node instanceof MethodCallExpr call) {
            rewriteSelector(call, constructorSelectors);
        } else if (node instanceof FieldAccessExpr field) {
            rewriteFieldSelector(field, constructorSelectors);
        } else if (node instanceof JmlMatchExpr match) {
            match.replace(expand(match, constructorSelectors));
        }
    }

    /**
     * {@code C.sel(args…)} is JMLtk's selector syntax; the plain call {@code sel(args…)} is
     * resolved against the destructor functions KeY generated for the datatype.
     */
    private static void rewriteSelector(MethodCallExpr call,
            Map<String, List<String>> constructorSelectors) {
        if (call.getScope().isEmpty()) {
            return;
        }
        Expression scope = call.getScope().get();
        if (scope instanceof NameExpr constructor
                && constructorSelectors.getOrDefault(constructor.getNameAsString(), List.of())
                        .contains(call.getNameAsString())) {
            call.setScope(null);
        }
    }

    /**
     * {@code C(...).sel} is the field-like form of a selector access; rewrite it to
     * {@code sel(C(...))}. Only accesses whose scope is a constructor application are rewritten,
     * because a selector name alone is ambiguous with an ordinary Java field.
     */
    private static void rewriteFieldSelector(FieldAccessExpr field,
            Map<String, List<String>> constructorSelectors) {
        if (!(field.getScope() instanceof MethodCallExpr constructor)
                || !constructorSelectors.containsKey(constructor.getNameAsString())
                || !constructorSelectors.get(constructor.getNameAsString())
                        .contains(field.getNameAsString())) {
            return;
        }
        field.replace(new MethodCallExpr(field.getNameAsString(), field.getScope()));
    }

    private static Expression expand(JmlMatchExpr match,
            Map<String, List<String>> constructorSelectors) {
        Expression scrutinee = match.getSelector().clone();
        Expression result = null;
        List<JmlMatchArm> arms = match.getArms();
        for (int i = arms.size() - 1; i >= 0; i--) {
            JmlMatchArm arm = arms.get(i);
            Map<String, Expression> bindings = new LinkedHashMap<>();
            Expression guard =
                patternGuard(arm.getPattern(), scrutinee.clone(), constructorSelectors, bindings);
            Expression body = substitute(arm.getBody().clone(), bindings);
            if (result == null) {
                // The last arm is the default: JMLtk validated that the match is exhaustive.
                result = body;
            } else if (guard == null) {
                // A variable/wildcard arm matches everything.
                result = body;
            } else {
                result = new ConditionalExpr(new EnclosedExpr(guard), new EnclosedExpr(body),
                    new EnclosedExpr(result));
            }
        }
        if (result == null) {
            throw new IllegalArgumentException("JML \\match without arms");
        }
        return new EnclosedExpr(result);
    }

    /**
     * Builds the test for a pattern applied to the given term and records the selector path of
     * every pattern variable in {@code bindings}.
     *
     * @return the test, or {@code null} for a pattern that matches everything
     */
    private static Expression patternGuard(JmlPattern pattern, Expression term,
            Map<String, List<String>> constructorSelectors, Map<String, Expression> bindings) {
        if (pattern instanceof JmlWildcardPattern) {
            return null;
        }
        if (pattern instanceof JmlVariablePattern variable) {
            bindings.put(variable.getNameAsString(), term);
            return null;
        }
        if (pattern instanceof JmlConstructorPattern constructorPattern) {
            String constructor = constructorPattern.getNameAsString();
            List<String> selectors = constructorSelectors.get(constructor);
            if (selectors == null
                    || selectors.size() != constructorPattern.getArguments().size()) {
                throw new IllegalArgumentException(
                    "Unknown JML constructor pattern '" + constructor + "("
                        + constructorPattern.getArguments().size() + " args)' at line "
                        + constructorPattern.getRange().map(r -> r.begin.line).orElse(0));
            }
            List<Expression> constructorArguments = new ArrayList<>();
            List<Expression> tests = new ArrayList<>();
            for (int i = 0; i < selectors.size(); i++) {
                Expression selectorTerm = new MethodCallExpr(selectors.get(i), term.clone());
                constructorArguments.add(selectorTerm.clone());
                Expression argumentTest = patternGuard(
                    constructorPattern.getArguments().get(i), selectorTerm, constructorSelectors,
                    bindings);
                if (argumentTest != null) {
                    tests.add(argumentTest);
                }
            }
            Expression constructorCall =
                new MethodCallExpr(constructor, constructorArguments.toArray(new Expression[0]));
            tests.add(0, new BinaryExpr(term, constructorCall, BinaryExpr.Operator.EQUALS));
            return conjunct(tests);
        }
        throw new IllegalArgumentException("Unsupported JML pattern: "
            + pattern.getClass().getSimpleName() + " at line "
            + pattern.getRange().map(r -> r.begin.line).orElse(0));
    }

    private static Expression conjunct(List<Expression> tests) {
        Expression result = tests.get(0);
        for (int i = 1; i < tests.size(); i++) {
            result = new BinaryExpr(new EnclosedExpr(result), new EnclosedExpr(tests.get(i)),
                BinaryExpr.Operator.AND);
        }
        return result;
    }

    private static Expression substitute(Expression body, Map<String, Expression> bindings) {
        if (bindings.isEmpty()) {
            return body;
        }
        if (body instanceof NameExpr name && bindings.containsKey(name.getNameAsString())) {
            return bindings.get(name.getNameAsString()).clone();
        }
        for (NameExpr name : body.findAll(NameExpr.class,
            n -> bindings.containsKey(n.getNameAsString()))) {
            name.replace(bindings.get(name.getNameAsString()).clone());
        }
        return body;
    }
}
