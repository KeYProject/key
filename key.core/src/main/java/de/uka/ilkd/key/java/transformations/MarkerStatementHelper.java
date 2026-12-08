/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;


import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.jml.stmt.JmlExpressionStmt;
import com.github.javaparser.ast.jml.stmt.JmlRefiningStmt;
import org.antlr.v4.runtime.ParserRuleContext;

/**
 * Helper class for marking {@code assert}/{@code assume}/{@code set} statements
 * in the JMLtk AST during the JML transformation.
 * <p>
 * The transformation ({@code JMLTransformer}) self-marks the respective nodes with these data
 * keys; the KeY loader ({@code JP2KeYConverter}) later reads them to create the corresponding
 * KeY AST statements.
 *
 * @author Alexander Weigl
 * @version 1 (3/4/26)
 */
public class MarkerStatementHelper {
    public static final int KIND_UNKNOWN = 0;
    public static final int KIND_ASSERT = 1;
    public static final int KIND_ASSUME = 2;
    public static final int KIND_SET = 3;

    /**
     * Marks a {@link JmlExpressionStmt} that represents an {@code assert} or {@code assume}
     * statement.
     */
    public static final DataKey<JmlExpressionStmt> KEY_ASSIGN = new DataKey<>() {
    };

    /**
     * Marks a {@link JmlExpressionStmt} that represents a {@code set} statement (a KeY-specific
     * assignment).
     */
    public static final DataKey<JmlExpressionStmt> KEY_ASSERT = new DataKey<>() {
    };

    /**
     * Marks a {@link com.github.javaparser.ast.jml.doc.JmlDocStmt} whose raw JML comment content
     * was re-parsed with KeY's own JML grammar because JMLtk could not parse it. The value is the
     * single {@code methodlevel_element} parse tree of that comment. Upstream statements that
     * JMLtk already converted produce no such marker (the leftover is then simply removed).
     */
    public static final DataKey<ParserRuleContext> KEY_JML_FALLBACK = new DataKey<>() {
    };

    /**
     * Marks the synthetic {@link com.github.javaparser.ast.stmt.BlockStmt} that replaces a JML
     * refining block ({@code //@ refining … //@ begin … //@ end}) in the program. Its value is
     * the {@link JmlRefiningStmt}, which carries the refining contract and stays the mapping
     * target of the KeY block contract.
     */
    public static final DataKey<JmlRefiningStmt> KEY_REFINING_BLOCK = new DataKey<>() {
    };

    /** Marks the synthesized KeY method of a JML {@code \lemma} declaration. */
    public static final DataKey<Boolean> KEY_LEMMA = new DataKey<>() {
    };

    /** The proof script ({@code \by …}) of a JML {@code \lemma} declaration. */
    public static final DataKey<de.uka.ilkd.key.nparser.KeyAst.JMLProofScript> KEY_LEMMA_SCRIPT =
        new DataKey<>() {
        };
}
