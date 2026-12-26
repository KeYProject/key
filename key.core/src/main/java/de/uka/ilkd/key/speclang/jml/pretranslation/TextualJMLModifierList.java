/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.List;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Location;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * A list of {@link JMLModifier}s that apply to some class-level element (e.g., field declaration,
 * method declaration).
 *
 * @author lanzinger
 */
@NullMarked
public final class TextualJMLModifierList extends TextualJMLConstruct {

    /** The parse trees of the modifiers, in the order of {@link #modifiers}. */
    private final List<? extends ParserRuleContext> contexts;

    /**
     * Creates the list of the given modifiers, located at the first of them.
     *
     * @param modifiers the modifiers
     * @param contexts the parse trees of the modifiers, in their order
     */
    public TextualJMLModifierList(ImmutableList<JMLModifier> modifiers,
            List<? extends ParserRuleContext> contexts) {
        super(modifiers);
        this.contexts = List.copyOf(contexts);
        setPosition(contexts.getFirst());
    }

    /**
     * Returns the location of a modifier.
     *
     * @param modifier a modifier of this list
     * @return the location
     */
    public Location getLocation(JMLModifier modifier) {
        return Location.fromToken(contexts.get(modifiers.toList().indexOf(modifier)).start);
    }

    @Override
    public String toString() {
        return modifiers.stream().map(JMLModifier::toString).reduce("", (s0, s1) -> s0 + " " + s1);
    }


    @Override
    public boolean equals(@Nullable Object o) {
        if (!(o instanceof TextualJMLModifierList ci)) {
            return false;
        }
        return modifiers.equals(ci.modifiers);
    }


    @Override
    public int hashCode() {
        return modifiers.hashCode();
    }
}
