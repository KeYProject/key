/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.Objects;

import de.uka.ilkd.key.speclang.njml.JmlAst;

import org.key_project.util.collection.ImmutableList;

/**
 * A JML model method declaration.
 */
public final class TextualJMLMethodDecl extends TextualJMLConstruct {
    private final JmlAst methodDefinition;

    public TextualJMLMethodDecl(ImmutableList<JMLModifier> modifiers, JmlAst methodDefinition) {
        super(modifiers);
        this.methodDefinition = methodDefinition;
        setPosition(methodDefinition);
    }

    public JmlAst getMethodDefinition() {
        return methodDefinition;
    }

    public String getMethodName() {
        var node = methodDefinition.node();
        if (node instanceof com.github.javaparser.ast.body.MethodDeclaration m) {
            return m.getNameAsString();
        }
        return String.valueOf(node);
    }

    @Override
    public String toString() {
        return methodDefinition.toString();
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (o == null || getClass() != o.getClass()) {
            return false;
        }
        TextualJMLMethodDecl that = (TextualJMLMethodDecl) o;
        return Objects.equals(methodDefinition, that.methodDefinition);
    }

    @Override
    public int hashCode() {
        return Objects.hash(methodDefinition);
    }

    public int getStateCount() {
        if (modifiers.contains(JMLModifier.TWO_STATE)) {
            return 2;
        }
        if (modifiers.contains(JMLModifier.NO_STATE)) {
            return 0;
        }
        return 1;
    }
}
