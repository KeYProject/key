/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import de.uka.ilkd.key.nparser.KeyAst;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * A JML assert/assume statement.
 */
public class TextualJMLAssertStatement extends TextualJMLConstruct {
    private final KeyAst.Expression context;
    private final String optLabel;
    private final KeyAst.@Nullable JMLProofScript assertionProof;
    private final Kind kind;

    public TextualJMLAssertStatement(Kind kind, KeyAst.Expression clause) {
        this(kind, clause, null, null);
    }

    public TextualJMLAssertStatement(Kind kind, KeyAst.Expression clause,
            KeyAst.@Nullable JMLProofScript assertionProof, String optLabel) {
        super(ImmutableList.nil(), kind.toString() + " " + clause);
        this.kind = kind;
        this.context = clause;
        this.assertionProof = assertionProof;
        this.optLabel = optLabel;
    }

    public KeyAst.Expression getContext() {
        return context;
    }

    public String getClauseText() {
        return context.getText();
    }

    public Kind getKind() {
        return kind;
    }

    public String getOptLabel() {
        return optLabel;
    }

    public enum Kind {
        ASSERT("assert"), ASSUME("assume");

        private final String name;

        Kind(String name) {
            this.name = name;
        }

        @Override
        public String toString() {
            return name;
        }
    }

    public KeyAst.@Nullable JMLProofScript getAssertionProof() {
        return assertionProof;
    }
}
