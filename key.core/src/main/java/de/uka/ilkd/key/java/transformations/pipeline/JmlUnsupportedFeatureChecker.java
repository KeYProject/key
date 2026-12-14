/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.jml.body.JmlBodyClauseKeyword;
import com.github.javaparser.ast.jml.body.JmlClassExprDeclaration;
import com.github.javaparser.ast.jml.body.JmlDatatypeDeclaration;
import com.github.javaparser.ast.jml.body.JmlLemmaDeclaration;
import com.github.javaparser.ast.jml.expr.JmlMatchExpr;
import com.github.javaparser.ast.jml.expr.JmlQuantifiedExpr;
import com.github.javaparser.ast.jml.stmt.JmlRefiningStmt;
import com.github.javaparser.ast.visitor.VoidVisitorAdapter;
import com.github.javaparser.jml.JmlQuantifierDesugarer;

/**
 * Rejects JMLtk constructs that KeY cannot translate yet, so that a specification is never
 * silently dropped or weakened (the reason for the front-end takeover).
 * <p>
 * JMLtk accepts more JML than KeY's specification translation supports. Before this guard those
 * constructs either disappeared without a trace (class level {@code \datatype} and
 * {@code \lemma} declarations, class {@code constraint} clauses, refining blocks in the snapshot
 * that do not yet parse them) or failed with an opaque parser/NPE error further down the
 * pipeline. Each construct now carries one explicit diagnostic naming the construct and its line
 * (see JMLTK_GAPS §27).
 * <p>
 * The guard runs after {@link JmlElementQuantifiers} rewrote the supported element-quantifier
 * domains, so {@link JmlQuantifiedExpr} only matches domains without a KeY translation
 * ({@code Iterable} domains, or domains whose type cannot be resolved).
 */
public final class JmlUnsupportedFeatureChecker extends VoidVisitorAdapter<Void> {

    private JmlUnsupportedFeatureChecker() {
        // no instances
    }

    /**
     * Rejects every JMLtk construct below {@code node} that KeY cannot translate yet.
     *
     * @param node the AST subtree to check (typically a compilation unit), or {@code null}
     */
    public static void check(Node node) {
        if (node != null) {
            node.accept(new JmlUnsupportedFeatureChecker(), null);
        }
    }

    @Override
    public void visit(JmlDatatypeDeclaration n, Void arg) {
        fail(n, "JML \\datatype declarations are not supported by KeY yet");
    }

    @Override
    public void visit(JmlLemmaDeclaration n, Void arg) {
        fail(n, "JML \\lemma declarations are not supported by KeY yet");
    }

    @Override
    public void visit(JmlRefiningStmt n, Void arg) {
        fail(n, "JML refining blocks are not supported by KeY yet");
    }

    @Override
    public void visit(JmlMatchExpr n, Void arg) {
        fail(n, "JML \\match expressions are not supported by KeY yet");
    }

    @Override
    public void visit(JmlQuantifiedExpr n, Void arg) {
        if (JmlQuantifierDesugarer.isElementQuantifier(n)) {
            fail(n, "JML element quantifier domains: only range (lo..hi) and array domains are "
                + "supported by KeY; this domain is not");
        }
        super.visit(n, arg);
    }

    @Override
    public void visit(ClassOrInterfaceDeclaration n, Void arg) {
        if (n.hasModifier(Modifier.DefaultKeyword.JML_MODEL)) {
            fail(n, "JML model classes are not supported by KeY yet");
        }
        super.visit(n, arg);
    }

    @Override
    public void visit(JmlClassExprDeclaration n, Void arg) {
        JmlBodyClauseKeyword kind = n.getKind().getValue();
        if (kind == JmlBodyClauseKeyword.CONSTRAINT
                || kind == JmlBodyClauseKeyword.CONSTRAINT_REDUNDANTLY) {
            fail(n, "JML class constraint clauses are not supported by KeY yet");
        }
        super.visit(n, arg);
    }

    private static void fail(Node n, String message) {
        String line = n.getRange().map(r -> " at line " + r.begin.line).orElse("");
        throw new IllegalArgumentException(message + line);
    }
}
