/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.Objects;

import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.util.collection.ImmutableList;

/**
 * A JML ghost label statement in textual form, such as {@code //@ label_name:}.
 */
public final class TextualJMLLabelStatement extends TextualJMLConstruct {
    private final String label;

    /**
     * Creates a textual ghost label statement from its parser context.
     *
     * @param modifiers the JML modifiers of the statement
     * @param context the parser context
     */
    public TextualJMLLabelStatement(ImmutableList<JMLModifier> modifiers,
            JmlParser.Label_statementContext context) {
        super(modifiers);
        this.label = context.IDENT().getText();
        setPosition(context);
    }

    /**
     * Returns the ghost label name.
     */
    public String getLabel() {
        return label;
    }

    @Override
    public String toString() {
        return "TextualJMLLabelStatement{" + "label='" + label + '\'' + '}';
    }

    @Override
    public boolean equals(Object o) {
        if (!(o instanceof TextualJMLLabelStatement other)) {
            return false;
        }
        return label.equals(other.label);
    }

    @Override
    public int hashCode() {
        return Objects.hash(label);
    }
}
