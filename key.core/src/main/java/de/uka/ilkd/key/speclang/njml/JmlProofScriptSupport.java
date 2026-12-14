/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.List;

import de.uka.ilkd.key.nparser.KeyAst;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.jml.proof.JmlProofArg;
import com.github.javaparser.ast.jml.proof.JmlProofCaseStmt;
import com.github.javaparser.ast.jml.proof.JmlProofCmdStmt;
import com.github.javaparser.ast.jml.proof.JmlProofObtainStmt;
import com.github.javaparser.ast.jml.proof.JmlProofStmt;
import org.jspecify.annotations.Nullable;

/**
 * Converts the JMLtk representation of a KeY proof script (a {@link JmlProofStmt} list as used by
 * JML assertions and lemma declarations) into KeY's own proof-script parse tree
 * ({@link KeyAst.JMLProofScript}).
 * <p>
 * JMLtk stores the script structurally; KeY's script engine works on the parse tree of its own
 * JML grammar. The text is reconstructed from the JMLtk nodes and re-parsed. A construct JMLtk
 * accepted but KeY's grammar cannot parse fails loudly instead of being dropped.
 */
public final class JmlProofScriptSupport {

    private JmlProofScriptSupport() {
    }

    /**
     * Re-parses a JMLtk proof script against KeY's own JML grammar.
     *
     * @param position the AST node the script belongs to (for source positions)
     * @param script the JMLtk proof statements, may be empty
     * @return the parse tree, or {@code null} if the script is empty
     * @throws IllegalArgumentException if a JMLtk proof statement has no KeY text form
     */
    public static KeyAst.@Nullable JMLProofScript toProofScript(Node position,
            NodeList<JmlProofStmt> script) {
        if (script.isEmpty()) {
            return null;
        }
        StringBuilder text = new StringBuilder("\\by { ");
        for (JmlProofStmt proofStmt : script) {
            appendProofStatement(text, proofStmt);
            text.append(' ');
        }
        text.append('}');
        JmlLexer lexer =
            JmlFacade.createLexer(JmlFacade.positionedString(position, text.toString()));
        lexer._mode = JmlLexer.expr;
        JmlParser parser = JmlFacade.createParser(lexer);
        var ctx = parser.assertionProof();
        parser.getErrorReporter().throwException();
        return KeyAst.JMLProofScript.fromContext(ctx);
    }

    private static void appendProofStatement(StringBuilder text, JmlProofStmt stmt) {
        if (stmt instanceof JmlProofCmdStmt cmd) {
            text.append(cmd.getName());
            for (JmlProofArg arg : cmd.getArgs()) {
                text.append(' ');
                arg.getLabel().ifPresent(label -> text.append(label).append(": "));
                text.append(arg.getExpr());
            }
            appendProofSuffix(text, cmd.getSuffix());
        } else if (stmt instanceof JmlProofObtainStmt obtain) {
            text.append("obtain ").append(obtain.getType()).append(' ').append(obtain.getVar());
            if (obtain.getKind() != null) {
                text.append(' ').append(obtain.getKind().jmlSymbol());
                obtain.getValue().ifPresent(value -> text.append(' ').append(value));
            }
            appendProofSuffix(text, obtain.getSuffix());
        } else if (stmt instanceof JmlProofCaseStmt caseStmt) {
            caseStmt.getLabel().ifPresentOrElse(
                label -> text.append("case ").append(label).append(": "),
                () -> text.append("case: "));
            for (JmlProofStmt command : caseStmt.getCommands()) {
                appendProofStatement(text, command);
                text.append(' ');
            }
        } else {
            throw new IllegalArgumentException("Unsupported JML proof statement: " + stmt);
        }
    }

    private static void appendProofSuffix(StringBuilder text, List<JmlProofStmt> suffix) {
        boolean hasCase = suffix.stream().anyMatch(JmlProofCaseStmt.class::isInstance);
        if (suffix.isEmpty()) {
            text.append(';');
        } else if (suffix.size() == 1 && !hasCase) {
            text.append("\\by ");
            appendProofStatement(text, suffix.getFirst());
        } else {
            text.append("\\by { ");
            for (JmlProofStmt proofStmt : suffix) {
                appendProofStatement(text, proofStmt);
                text.append(' ');
            }
            text.append('}');
        }
    }
}
