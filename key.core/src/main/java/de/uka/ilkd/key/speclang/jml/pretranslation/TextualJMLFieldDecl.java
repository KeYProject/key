/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;

/**
 * A JML field or local variable (!) declaration (ghost or model) in textual form. For simiplicity,
 * at the moment this class is also used for local variable declarations, which has the caveat that
 * visibility modifiers are also allowed there.
 */
public final class TextualJMLFieldDecl extends TextualJMLConstruct {

    private final JmlParser.Field_declarationContext decl;
    private final JmlParser.DeclaratorContext declarator;


    public TextualJMLFieldDecl(ImmutableList<JMLModifier> modifiers,
            JmlParser.Field_declarationContext decl, JmlParser.DeclaratorContext declarator) {
        super(modifiers);
        assert decl != null;
        assert declarator != null;
        this.decl = decl;
        this.declarator = declarator;
        setPosition(declarator);
    }


    public JmlParser.@NonNull Field_declarationContext getDecl() {
        return decl;
    }


    /**
     * @return the declarator this construct stands for; a declaration may declare several fields
     */
    public JmlParser.DeclaratorContext getDeclarator() {
        return declarator;
    }


    @Override
    public String toString() {
        return declarator.toString();
    }


    @Override
    public boolean equals(@org.jspecify.annotations.Nullable Object o) {
        if (!(o instanceof TextualJMLFieldDecl fd)) {
            return false;
        }
        return modifiers.equals(fd.modifiers) && declarator.equals(fd.declarator);
    }


    @Override
    public int hashCode() {
        return modifiers.hashCode() + declarator.hashCode();
    }
}
