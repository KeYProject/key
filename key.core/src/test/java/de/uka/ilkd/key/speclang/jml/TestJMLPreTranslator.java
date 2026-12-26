/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.util.Objects;

import de.uka.ilkd.key.speclang.jml.pretranslation.Behavior;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase;
import de.uka.ilkd.key.speclang.njml.*;

import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.api.Test;

import static de.uka.ilkd.key.speclang.njml.JmlLexer.*;
import static org.junit.jupiter.api.Assertions.*;


// The test assumes the loaded Java model is fully initialised (non-null lookups).
@SuppressWarnings("NullAway")
public class TestJMLPreTranslator {
    private ImmutableList<TextualJMLConstruct> parseMethodSpec(String ms) {
        return new PreParser().parseClassLevel(ms);
    }

    // region lexing
    @Test
    public void testMarkerDecision() {
        JmlMarkerDecision m = new JmlMarkerDecision(null);
        assertFalse(m.isActiveJmlSpec("+OPENJML"));
        assertFalse(m.isActiveJmlSpec("-key+key"));
        assertTrue(m.isActiveJmlSpec("-other"));
        assertTrue(m.isActiveJmlSpec("+key"));
        assertTrue(m.isActiveJmlSpec("+KEY"));
        assertFalse(m.isActiveJmlSpec("-"));
        assertTrue(m.isActiveJmlSpec("key"));
        assertFalse(m.isActiveJmlSpec("+"));

    }

    @Test
    public void testEnabledKeysLexer() {
        String contract = "/*-key@ invariant x == 54; */";
        lex(contract, COMMENT);
    }

    @Test
    public void testSemicolonInParentheses() {
        lex("ensures (\\forall int i; true; f(i));", ENSURES, WS, LPAREN, FORALL, WS, INT, WS,
            IDENT, SEMI, WS, TRUE, SEMI, WS, IDENT, LPAREN, IDENT, RPAREN, RPAREN, SEMI_TOPLEVEL,
            EOF);
    }

    @Test
    public void testParenthesesOfIf() {
        lex("if (f(x)) return x;", IF, WS, LPAREN, IDENT, LPAREN, IDENT, RPAREN, RPAREN, WS, RETURN,
            WS, IDENT, SEMI_TOPLEVEL, EOF);
    }

    /**
     * ANTLR stores the start state of a mode only if no rule of the mode begins with a predicate.
     * Otherwise it computes the start state again for every token.
     */
    @Test
    public void testStartStatesAreStored() {
        JmlLexer lexer = JmlFacade.createLexer("ensures s == \"a\" /* comment */;");
        lexer.getAllTokens();
        for (int mode = 0; mode < lexer.getModeNames().length; mode++) {
            assertNotNull(lexer.getInterpreter().getDFA(mode).s0, lexer.getModeNames()[mode]);
        }
    }

    @Test
    public void testLexer1() {
        String in = """
                /*@ normal_behavior
                     requires true;
                  */""";
        lex(in, JML_ML_START, WS, NORMAL_BEHAVIOR, WS, REQUIRES);
    }

    @Test
    public void testLexer2() {
        lex("ensures //-key@ this should be ignored\n" + "true;", ENSURES, WS, COMMENT, WS, TRUE,
            SEMI_TOPLEVEL, EOF);
    }

    @Test
    public void testLexer3() {
        lex("ensures      /*-key@ this should be ignored */ true;", ENSURES, WS, COMMENT, WS, TRUE,
            SEMI_TOPLEVEL, EOF);
    }

    @Test
    public void testLexer4() {
        lex("/*-openjml@ ensures true; */", JML_ML_START, WS, ENSURES, WS, TRUE, SEMI_TOPLEVEL, WS,
            JML_ML_END, EOF);
    }

    @Test
    public void testLexer5() {
        lex("/*@ pure */ /*@ ensures true;", JML_ML_START, WS, PURE, WS, JML_ML_END, WS,
            JML_ML_START, WS, ENSURES, WS, TRUE, SEMI_TOPLEVEL, EOF);
    }

    @Test
    public void testLexer6() {
        lex("""
                //@ normal_behaviour
                //@  ensures false
                //@          || true;
                //@  assignable \\nothing;
                //@ also exceptional_behaviour
                //@  requires o == null;
                //@  signals Exception;
                """, JML_SL_START, WS,
            NORMAL_BEHAVIOR, WS, JML_SL_START, WS, ENSURES, WS);
    }

    @Test
    public void testLexer7() {
        lex("//+ESC@ special comment for ESC", SL_COMMENT);
    }

    @Test
    public void testLexer8() {
        lex("//+ESC+key@ behaviour", JML_SL_START, WS, BEHAVIOR);
    }

    @Test
    public void testLexer9() {
        lex("//+ESC+key-key@ behaviour", SL_COMMENT);
    }

    @Test
    public void testLexer10() {
        lex("//-@ behaviour", SL_COMMENT);
        lex("//+key+@ behaviour", SL_COMMENT);
        // unclear which is wanted for "//key@ behaviour"
        // currently "key" is ignored
    }

    private void lex(String in, int... expected) {
        JmlLexer lexer = JmlFacade.createLexer(in);
        Token t;
        int idx = 0;
        do {
            t = lexer.nextToken();
            System.out.printf("%s\n", t);
            if (idx < expected.length) {
                assertEquals(expected[idx], t.getType(),
                    String.format("Token wanted '%s', but got '%s'. ",
                        lexer.getVocabulary().getDisplayName(expected[idx]),
                        lexer.getVocabulary().getDisplayName(t.getType())));
                idx++;
            }
        } while (t.getType() != -1);
    }
    // endregion

    @Test
    public void testSimpleSpec() {
        ImmutableList<TextualJMLConstruct> constructs =
            parseMethodSpec("""
                    /*@ normal_behavior
                         requires true;
                      */""");

        assertNotNull(constructs);
        assertEquals(1, constructs.size());
        assertTrue(constructs.head() instanceof TextualJMLSpecCase);
        TextualJMLSpecCase specCase = (TextualJMLSpecCase) constructs.head();

        assertSame(Behavior.NORMAL_BEHAVIOR, specCase.getBehavior());
        assertEquals(1, specCase.getRequires().size());
        assertEquals(0, specCase.getAssignable().size());
        assertEquals(0, specCase.getEnsures().size());
        assertEquals(0, specCase.getSignals().size());
        assertEquals(0, specCase.getSignalsOnly().size());
        assertEquals("requirestrue;",
            Objects.requireNonNull(specCase.getRequires().head().first, "the clause is labeled")
                    .getText().trim());
    }


    @Test
    public void testComplexSpec() {
        ImmutableList<TextualJMLConstruct> constructs =
            parseMethodSpec("""
                    /*@ behaviour
                      @  requires true;
                      @  requires a!=null && (\\forall int i; 0 <= i && i <= 2; \\dl_f(i) );
                      @  ensures false;
                      @  signals (Exception) e;
                      @  signals_only onlythis;
                      @  assignable \\nothing;
                      @*/""");

        assertNotNull(constructs);
        assertEquals(1, constructs.size());
        assertTrue(constructs.head() instanceof TextualJMLSpecCase);
        TextualJMLSpecCase specCase = (TextualJMLSpecCase) constructs.head();

        assertSame(Behavior.BEHAVIOR, specCase.getBehavior());
        assertEquals(2, specCase.getRequires().size());
        assertEquals(1, specCase.getAssignable().size());
        assertEquals(1, specCase.getEnsures().size());
        assertEquals(1, specCase.getSignals().size());
        assertEquals(1, specCase.getSignalsOnly().size());

        System.out.println(specCase);

        assertEquals("ensuresfalse;",
            Objects.requireNonNull(specCase.getEnsures().head().first, "the clause is labeled")
                    .getText().trim());
        assertEquals("assignable\\nothing;",
            Objects.requireNonNull(specCase.getAssignable().head().first, "the clause is labeled")
                    .getText().trim());
        assertEquals("signals(Exception)e;",
            Objects.requireNonNull(specCase.getSignals().head().first, "the clause is labeled")
                    .getText().trim());
        assertEquals("signals_onlyonlythis;",
            Objects.requireNonNull(specCase.getSignalsOnly().head().first,
                "the clause is labeled")
                    .getText().trim());
        assertEquals("requirestrue;",
            Objects.requireNonNull(specCase.getRequires().head().first, "the clause is labeled")
                    .getText().trim());
    }


    @Test
    public void testMultipleSpecs() {
        ImmutableList<TextualJMLConstruct> constructs = parseMethodSpec(
            """
                    //@ normal_behaviour
                    //@  ensures false
                    //@          || true;
                    //@  assignable \\nothing;
                    //@ also exceptional_behaviour
                    //@  requires o == null;
                    //@  signals (Exception) e;
                    """);

        assertNotNull(constructs);
        assertEquals(2, constructs.size());
        assertTrue(constructs.head() instanceof TextualJMLSpecCase);
        assertTrue(constructs.tail().head() instanceof TextualJMLSpecCase);
        TextualJMLSpecCase specCase1 = (TextualJMLSpecCase) constructs.head();
        TextualJMLSpecCase specCase2 = (TextualJMLSpecCase) constructs.tail().head();

        assertSame(Behavior.NORMAL_BEHAVIOR, specCase1.getBehavior());
        assertEquals(0, specCase1.getRequires().size());
        assertEquals(1, specCase1.getAssignable().size());
        assertEquals(1, specCase1.getEnsures().size());
        assertEquals(0, specCase1.getSignals().size());
        assertEquals(0, specCase1.getSignalsOnly().size());

        assertSame(Behavior.EXCEPTIONAL_BEHAVIOR, specCase2.getBehavior());
        assertEquals(1, specCase2.getRequires().size());
        assertEquals(0, specCase2.getAssignable().size());
        assertEquals(0, specCase2.getEnsures().size());
        assertEquals(1, specCase2.getSignals().size());
        assertEquals(0, specCase2.getSignalsOnly().size());
    }

    @Test
    public void testNestedSpecCases() {
        ImmutableList<TextualJMLConstruct> constructs = parseMethodSpec(
            """
                    /*@ requires a;
                      @ ensures b;
                      @ {| requires c;
                      @    ensures d;
                      @ also
                      @    requires e;
                      @    ensures f;
                      @ |}
                      @*/
                    """);

        // the clauses before the nesting are inherited by every nested case; the bare outer
        // case is not a specification case of its own (issue #220)
        assertEquals(2, constructs.size());
        TextualJMLSpecCase first = (TextualJMLSpecCase) constructs.head();
        TextualJMLSpecCase second = (TextualJMLSpecCase) constructs.tail().head();

        assertEquals(2, first.getRequires().size());
        assertEquals("requiresa;", first.getRequires().head().first.getText().trim());
        assertEquals("requiresc;", first.getRequires().tail().head().first.getText().trim());
        assertEquals(2, first.getEnsures().size());
        assertEquals("ensuresb;", first.getEnsures().head().first.getText().trim());
        assertEquals("ensuresd;", first.getEnsures().tail().head().first.getText().trim());

        assertEquals(2, second.getRequires().size());
        assertEquals("requiresa;", second.getRequires().head().first.getText().trim());
        assertEquals("requirese;", second.getRequires().tail().head().first.getText().trim());
        assertEquals(2, second.getEnsures().size());
        assertEquals("ensuresb;", clauseText(second.getEnsures().head().first));
        assertEquals("ensuresf;", clauseText(second.getEnsures().tail().head().first));
    }

    /** Returns the text of a specification clause that the test expects to be present. */
    private static String clauseText(@Nullable ParserRuleContext clause) {
        return Objects.requireNonNull(clause, "the clause is present").getText().trim();
    }

    @Test
    public void testAtInModelmethod() {
        parseMethodSpec("""
                /*@ model_behaviour
                  @   requires true;
                  @ model int f(int x) {
                  @   return x+1;
                  @ }
                  @*/""");
    }

    @Test
    @Disabled
    public void disabled_testMLCommentEndInSLComment1() {
        assertThrows(Exception.class, () -> parseMethodSpec("//@ requires @*/ true;"),
            "Characters '@*/' should not be parsed");
    }

    @Test
    @Disabled
    public void disabled_testMLCommentEndInSLComment2() {
        parseMethodSpec("//@ requires */ true;");
    }

    @Test
    public void testFailure() {
        assertThrows(Exception.class,
            () -> parseMethodSpec("/*@ normal_behaviour \n @ signals ohoh;  @*/"));
    }

    @Test
    public void testFailure2() {
        assertThrows(Exception.class, () -> parseMethodSpec(
            """
                    /*@ behaviour
                      @  requires (;((;;);();();(();;;(;)));
                      @*/"""));
    }
}
