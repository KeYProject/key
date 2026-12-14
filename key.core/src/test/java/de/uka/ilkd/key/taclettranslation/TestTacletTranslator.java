/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.taclettranslation;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.nparser.ParsingFacade;
import de.uka.ilkd.key.nparser.builder.ExpressionBuilder;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.rule.Taclet;

import org.key_project.logic.Namespace;
import org.key_project.logic.op.sv.SchemaVariable;

import org.antlr.v4.runtime.CharStreams;
import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

// JUnit initializes these fields per test (@BeforeEach); the Initialization Checker
// cannot see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class TestTacletTranslator {

    private NamespaceSet nss;
    private Services services;
    private KeyIO io;
    // set by parseTaclet, which every test runs before parsing terms
    private @Nullable Namespace<SchemaVariable> lastSchemaNamespace;


    // some methods essentially "stolen" from TestTacletParser

    private final static String DECLS = """
            \\sorts { S; }
            \\functions {
              S const1;
              S const2;
            }
            \\schemaVariables {
              \\formula phi, psi, tau, assume_left, assume_right, add_left, add_right;
              \\term S x;
              \\variables S z;
            }
            """;


    @BeforeEach
    public void setUp() throws Exception {
        nss = new NamespaceSet();
        services = new Services(AbstractProfile.getDefaultProfile());
        services.activateJava(null);
        io = new KeyIO(services, nss);
    }

    private JTerm parseTerm(String s) {
        KeyAst.Term ctx = ParsingFacade.parseExpression(CharStreams.fromString(s));
        return (JTerm) ctx.accept(new ExpressionBuilder(services, nss,
            Objects.requireNonNull(lastSchemaNamespace,
                "a taclet must have been parsed before terms are parsed")));
    }

    private Taclet parseTaclet(String s) {
        try {
            KeyIO.Loader load = io.load(s);
            List<Taclet> taclets =
                load.parseFile().loadDeclarations().loadSndDegreeDeclarations().loadTaclets();
            lastSchemaNamespace = load.getSchemaNamespace();
            return taclets.get(0);
        } catch (Exception e) {
            throw new RuntimeException("No Taclet in '" + s + "'", e);
        }
    }

    private void testTaclet(String tacletString, String termString) {
        tacletString = DECLS + "\n\\rules { " + tacletString + "; }";

        Taclet taclet = parseTaclet(tacletString);
        JTerm expected = parseTerm(termString);
        JTerm translation = SkeletonGenerator.DEFAULT_TACLET_TRANSLATOR.translate(taclet, services);

        Assertions.assertEquals(expected, translation,
            "Taclet " + taclet.name() + " not translated as expected");
    }

    //
    // The actual test cases go here
    //

    @Test
    public void testPropositional1() {
        testTaclet(
            """
                    propositional1 {\s
                    \\assumes( assume_left ==> assume_right )\s
                    \\find( const1 )\s
                    \\replacewith( const2 )\s
                    \\add( add_left ==> add_right )\s
                    ;\s
                    \\add( psi ==> ) }""",

            // second case first. no replace means const1=const1

            "  ((const1 = const1 -> (!psi))" + " & (const1 = const2 -> (add_left -> add_right))) "
                + " -> (assume_left -> assume_right)");
    }

    @Test
    public void testPropositional2() {
        testTaclet(
            """
                    propositionalLeft {\s
                    \\assumes( assume_left ==> assume_right )\s
                    \\find( phi ==> )\s
                    \\replacewith( psi ==> )\s
                    \\add( add_left ==> add_right )\s
                    ;\s
                    \\add( tau ==> )\s
                    ;\s
                    \\replacewith( ==> psi )}""",

            // last case first.

            "  (psi" + " & !tau " + " & (!psi | (add_left -> add_right))) "
                + " -> (!phi | (assume_left -> assume_right))");
    }

    @Test
    public void testNoPolarity() {
        testTaclet(
            """
                    noPolarity {\s
                    \\assumes( assume_left ==> assume_right )\s
                    \\find( phi  )\s
                    \\replacewith( psi );\s
                    \\replacewith( tau )}""",

            // last case first.

            "  (!(phi <-> tau)" + " & !(phi <-> psi)) " + " -> (assume_left -> assume_right)");
    }

    @Test
    public void testPositivePolarity() {
        testTaclet(
            """
                    positivePolarity {\s
                    \\assumes( assume_left ==> assume_right )\s
                    \\find( phi  )\s
                    \\succedentPolarity\s
                    \\replacewith( psi );\s
                    \\replacewith( tau )}""",

            // last case first.
            // for positive polarity w/o assumption,
            // this is equivalent to (tau -> phi) | (psi -> phi)

            "  (!(tau -> phi)" + " & !(psi -> phi)) " + " -> (assume_left -> assume_right)");
    }

    @Test
    public void testNegativePolarity() {
        testTaclet(
            """
                    negativePolarity {\s
                    \\assumes( assume_left ==> assume_right )\s
                    \\find( phi  )\s
                    \\antecedentPolarity\s
                    \\replacewith( psi );\s
                    \\replacewith( tau )}""",

            // last case first.
            // for negative polarity w/o assumption,
            // this is equivalent to (tau <- phi) | (psi <- phi)

            "  (!(phi -> tau)" + " & !(phi -> psi)) " + " -> (assume_left -> assume_right)");
    }

    // TODO check refusal of varconds
    // TODO check skolem generation etc ...

}
