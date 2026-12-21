/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import de.uka.ilkd.key.nparser.KeyAst;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.jml.proof.JmlProofStmt;
import org.jspecify.annotations.Nullable;

/**
 * Converts the JMLtk representation of a KeY proof script (a {@link JmlProofStmt} list as used by
 * JML assertions and lemma declarations) into KeY's own proof-script AST
 * ({@link KeyAst.JMLProofScript}).
 */
public final class JmlProofScriptSupport {

    private JmlProofScriptSupport() {
    }

    /**
     * Converts a JMLtk proof script into KeY's proof-script AST.
     *
     * @param position the AST node the script belongs to (for source positions)
     * @param script the JMLtk proof statements, may be empty
     * @return the proof script, or {@code null} if the script is empty
     */
    public static KeyAst.@Nullable JMLProofScript toProofScript(Node position,
            NodeList<JmlProofStmt> script) {
        return KeyAst.JMLProofScript.fromScript(script);
    }
}
