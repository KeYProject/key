/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.NonNull;


/**
 * A JML class invariant declaration in textual form.
 */
public final class TextualJMLClassInv extends TextualJMLConstruct {
    private final @NonNull ParserRuleContext inv;
    private final boolean free;

    public TextualJMLClassInv(@NonNull ImmutableList<JMLModifier> modifiers,
            @NonNull ParserRuleContext inv,
            String name, boolean free) {
        super(modifiers, name);
        assert inv != null;
        this.inv = inv;
        this.name = name;
        this.free = free;
        setPosition(inv);
    }

    public TextualJMLClassInv(@NonNull ImmutableList<JMLModifier> modifiers,
            JmlParser.@NonNull Class_invariantContext inv, boolean free) {
        this(modifiers, inv, null, free);
    }

    public @NonNull ParserRuleContext getInv() {
        return inv;
    }


    @Override
    public String toString() {
        return inv.toString();
    }


    @Override
    public boolean equals(@org.jspecify.annotations.Nullable Object o) {
        if (!(o instanceof TextualJMLClassInv ci)) {
            return false;
        }
        return modifiers.equals(ci.modifiers) && inv.equals(ci.inv);
    }


    @Override
    public int hashCode() {
        return modifiers.hashCode() + inv.hashCode();
    }

    public String getName() {
        return name;
    }

    public boolean isFree() {
        return free;
    }

}
