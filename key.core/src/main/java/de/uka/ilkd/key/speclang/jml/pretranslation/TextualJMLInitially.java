/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import de.uka.ilkd.key.speclang.njml.JmlAst;

import org.key_project.util.collection.ImmutableList;


/**
 * A JML initially clause declaration in textual form.
 *
 * @author Daniel Bruns
 */
public final class TextualJMLInitially extends TextualJMLConstruct {

    private final JmlAst inv;


    public TextualJMLInitially(ImmutableList<JMLModifier> modifiers, JmlAst inv) {
        super(modifiers);
        assert inv != null;
        this.inv = inv;
        setPosition(inv);
    }

    public JmlAst getInv() {
        return inv;
    }

    @Override
    public String toString() {
        return inv.toString();
    }


    @Override
    public boolean equals(Object o) {
        if (!(o instanceof TextualJMLInitially ci)) {
            return false;
        }
        return modifiers.equals(ci.modifiers) && inv.equals(ci.inv);
    }


    @Override
    public int hashCode() {
        return modifiers.hashCode() + inv.hashCode();
    }
}
