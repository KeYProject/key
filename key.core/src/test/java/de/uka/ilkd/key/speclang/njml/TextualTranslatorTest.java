/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.speclang.jml.pretranslation.JMLModifier;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLAssertStatement;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLDepends;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase;

import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertTrue;

public class TextualTranslatorTest {

    /**
     * Testcases for issue 1667 asserts and assumes were inserted into constructs in the wrong order
     * This is a problem when they follow directly after each other as they got swapped when
     * building the AST so the intuitive an assumption can be used in the following assert didn't
     * work out.
     */
    @Test
    public void constructsOrderRightAssumeAssert() {
        String expr = "/*@assume i == 0;\n@assert i != 1;*/";
        JmlLexer lexer = JmlFacade.createLexer(expr);
        JmlParser p = JmlFacade.createParser(lexer);
        JmlParser.Methodlevel_commentContext ctx = p.methodlevel_comment();
        TextualTranslator translator = new TextualTranslator(true);
        ctx.accept(translator);
        final ImmutableList<TextualJMLConstruct> constructs = translator.constructs;
        assertEquals(2, constructs.size());
        assertTrue(constructs.head() instanceof TextualJMLAssertStatement);
        assertEquals(TextualJMLAssertStatement.Kind.ASSUME,
            ((TextualJMLAssertStatement) constructs.head()).getKind());
        assertTrue(constructs.tail().head() instanceof TextualJMLAssertStatement);
        assertEquals(TextualJMLAssertStatement.Kind.ASSERT,
            ((TextualJMLAssertStatement) constructs.tail().head()).getKind());
    }

    @Test
    public void constructsOrderRightAssertAssume() {
        String expr = "//@assert i == 0;\n//@assume i != 1;";
        JmlLexer lexer = JmlFacade.createLexer(expr);
        JmlParser p = JmlFacade.createParser(lexer);
        JmlParser.Methodlevel_commentContext ctx = p.methodlevel_comment();
        TextualTranslator translator = new TextualTranslator(true);
        ctx.accept(translator);
        final ImmutableList<TextualJMLConstruct> constructs = translator.constructs;
        assertEquals(2, constructs.size());
        assertTrue(constructs.head() instanceof TextualJMLAssertStatement);
        assertEquals(TextualJMLAssertStatement.Kind.ASSERT,
            ((TextualJMLAssertStatement) constructs.head()).getKind());
        assertTrue(constructs.tail().head() instanceof TextualJMLAssertStatement);
        assertEquals(TextualJMLAssertStatement.Kind.ASSUME,
            ((TextualJMLAssertStatement) constructs.tail().head()).getKind());
    }

    /**
     * Issue 1253: an accessible clause at the start of a specification case is a clause of that
     * specification case.
     */
    @Test
    public void accessibleClauseAtStartOfSpecificationCase() {
        final ImmutableList<TextualJMLConstruct> constructs =
            new PreParser().parseClassLevel("/*@ accessible x;\n  @ requires y > 0;\n  @*/");
        assertEquals(1, constructs.size());
        final TextualJMLSpecCase specCase =
            assertInstanceOf(TextualJMLSpecCase.class, constructs.head());
        final List<Class<?>> clauses = new ArrayList<>();
        specCase.getClauses().forEach(clause -> clauses.add(clause.getClass()));
        assertEquals(List.of(JmlParser.Accessible_clauseContext.class,
            JmlParser.Requires_clauseContext.class), clauses);
    }

    /**
     * Issue 3937: a depends clause with a visibility modifier is translated to a single
     * {@link TextualJMLDepends}, without a specification case.
     */
    @Test
    public void dependsClauseWithModifier() {
        final ImmutableList<TextualJMLConstruct> constructs =
            new PreParser().parseClassLevel("//@ public accessible \\inv : footprint;");
        assertEquals(1, constructs.size());
        final TextualJMLDepends depends =
            assertInstanceOf(TextualJMLDepends.class, constructs.head());
        assertEquals(List.of(JMLModifier.PUBLIC), depends.getModifiers().toList());
    }

    @Test
    public void dependsClauseWithMeasuredBy() {
        final ImmutableList<TextualJMLConstruct> constructs = new PreParser()
                .parseClassLevel("//@ accessible \\inv : footprint \\measured_by size;");
        assertEquals(1, constructs.size());
        assertInstanceOf(TextualJMLDepends.class, constructs.head());
    }
}
