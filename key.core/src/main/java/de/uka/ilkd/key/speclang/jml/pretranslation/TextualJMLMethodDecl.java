/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.Objects;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.java.StringUtil;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.NonNull;

/**
 * A JML model method declaration in textual form.
 */
public final class TextualJMLMethodDecl extends TextualJMLConstruct {
    private final JmlParser.@NonNull Method_declarationContext methodDefinition;


    public TextualJMLMethodDecl(@NonNull ImmutableList<JMLModifier> modifiers,
            JmlParser.@NonNull Method_declarationContext methodDefinition) {
        super(modifiers);
        this.methodDefinition = methodDefinition;
        setPosition(methodDefinition);
    }

    public @NonNull String getParsableDeclaration() {
        String m = modifiers.stream().map(it -> {
            if (JMLTransformer.JAVA_MODS.contains(it)) {
                return it.toString();
            } else {
                JMLModifier jmlModifier = JMLModifier.valueOf(it.name());
                if (jmlModifier == JMLModifier.NON_NULL || jmlModifier == JMLModifier.NULLABLE) {
                    return "/*@ " + jmlModifier + " @*/";
                } else {
                    return StringUtil.repeat(" ", it.toString().length());
                }
            }
        }).collect(Collectors.joining(" "));

        String paramsString = methodDefinition.param_list().param_decl().stream()
                .map(it -> (it.NULLABLE() != null ? "/*@ nullable @*/"
                        : it.NON_NULL() != null ? "/*@ non_null @*/" : "")
                    + " " + it.typespec().getText() + " " + it.p.getText()
                    + StringUtil.repeat("[]", it.LBRACKET().size()))
                .collect(Collectors.joining(","));
        return String.format("%s %s %s (%s);", m, methodDefinition.typespec().getText(),
            getMethodName(), paramsString);
    }

    public JmlParser.@NonNull Method_declarationContext getDecl() {
        return methodDefinition;
    }

    public String getMethodName() {
        return methodDefinition.IDENT().getText();
    }

    public @NonNull ParserRuleContext getMethodDefinition() {
        return methodDefinition;
    }

    @Override
    public String toString() {
        return methodDefinition.getText();
    }

    @Override
    public boolean equals(@org.jspecify.annotations.Nullable Object o) {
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
