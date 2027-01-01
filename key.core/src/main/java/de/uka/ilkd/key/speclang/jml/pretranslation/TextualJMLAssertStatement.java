/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import de.uka.ilkd.key.speclang.njml.JmlProofScript;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.ast.expr.Expression;
import org.jspecify.annotations.Nullable;

/**
 * A JML assert/assume statement.
 */
public class TextualJMLAssertStatement extends TextualJMLConstruct {
    private final Expression context;
    private final String optLabel;
    private final @Nullable JmlProofScript assertionProof;
    private final Kind kind;

    public TextualJMLAssertStatement(Kind kind, Expression clause) {
        this(kind, clause, null, null);
    }

    public TextualJMLAssertStatement(Kind kind, Expression clause,
            @Nullable JmlProofScript assertionProof, String optLabel) {
        super(ImmutableList.nil(), kind.toString() + " " + clause);
        this.kind = kind;
        this.context = clause;
        this.assertionProof = assertionProof;
        this.optLabel = optLabel;
    }

    public Expression getContext() {
        return context;
    }

    public String getClauseText() {
        return context.toString();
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

    public @Nullable JmlProofScript getAssertionProof() {
        return assertionProof;
    }
}
