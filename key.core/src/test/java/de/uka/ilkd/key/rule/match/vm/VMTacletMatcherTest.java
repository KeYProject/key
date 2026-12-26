/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.match.vm;

import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.parser.ParserException;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.rule.FindTaclet;
import de.uka.ilkd.key.rule.MatchConditions;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.Name;
import org.key_project.prover.rules.instantiation.MatchResultInfo;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

// JUnit creates the test state per test (@BeforeEach/@BeforeAll); the Initialization
// Checker cannot see that lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class VMTacletMatcherTest {

    private static final int NR_TACLETS = 6;
    public static final MatchResultInfo EMPTY_MATCHCONDITIONS =
        MatchConditions.EMPTY_MATCHCONDITIONS;

    private static Services services;
    private static final Taclet[] taclet = new Taclet[NR_TACLETS];
    private static final VMTacletMatcher[] matcher = new VMTacletMatcher[NR_TACLETS];

    static {// for JUnit 3
        init();
    }

    @BeforeAll
    public static void init() {
        ProofAggregate pa = HelperClassForTests.parse(
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("tacletmatch")
                    .resolve("tacletMatch1.key"));
        Proof proof = Objects.requireNonNull(pa.getFirstProof(), "the archive has the test proof");
        var initConfig =
            Objects.requireNonNull(proof.getInitConfig(), "the proof has an init config");

        for (int i = 0; i < NR_TACLETS; i++) {
            String name = "taclet_match_rule_" + (i + 1);
            taclet[i] = Objects
                    .requireNonNull(initConfig.lookupActiveTaclet(new Name(name)),
                        "Taclet required for test not found: " + name);
            assertTrue(taclet[i] instanceof FindTaclet,
                "Taclet should be a FindTaclet, but is not.");
            matcher[i] = new VMTacletMatcher(taclet[i]);
        }
        services = pa.getFirstProof().getServices();
    }

    @Test
    public void testMatchPropositionalFormula() throws ParserException {
        JTerm findTerm = ((FindTaclet) taclet[0]).find();

        final String[] matchingFormulas =
            { "A & B", "(!A | (A<->B)) & B", "A & (B & A)", "(\\forall int x; x>=0) & A" };

        for (String fml : matchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);

            MatchResultInfo mc =
                Objects.requireNonNull(
                    matcher[0].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services),
                    "Expected that " + findTerm + " matches " + toMatch + " but did not.");
            assertSame(
                Objects.requireNonNull(mc.getInstantiations().lookupValue(new Name("phi")),
                    "phi is instantiated"),
                toMatch.sub(0));
            assertSame(
                Objects.requireNonNull(mc.getInstantiations().lookupValue(new Name("psi")),
                    "psi is instantiated"),
                toMatch.sub(1));
        }


        final String[] notMatchingFormulas = { "A | (B & A)", "A", "\\forall int x;(x>=0 & A)" };
        for (String fml : notMatchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);
            MatchResultInfo mc =
                matcher[0].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services);

            assertNull(mc,
                "Expected that " + findTerm + " does not match " + toMatch + " but it did.");
        }
    }

    @Test
    public void testMatchFunctionTerm() throws ParserException {

        JTerm findTerm = ((FindTaclet) taclet[1]).find();

        final String[] matchingFormulas = { "f(1, 1, 2)", "f(c, c, d)" };

        for (String fml : matchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);

            MatchResultInfo mc =
                Objects.requireNonNull(
                    matcher[1].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services),
                    "Expected that " + findTerm + " matches " + toMatch + " but did not.");
        }

        final String[] notMatchingFormulas = { "f(1,2,1)", "g(1,1,2)", "g(1,2,1)", "h(1,1)",
            "h(1,2)", "c", "z(1,1,1,1)", "f(c,d,c)" };
        for (String fml : notMatchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);
            MatchResultInfo mc =
                matcher[1].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services);

            assertNull(mc,
                "Expected that " + findTerm + " does not match " + toMatch + " but it did.");
        }


    }

    @Test
    public void matchVarBindingTermSingle() throws ParserException {
        JTerm findTerm = ((FindTaclet) taclet[2]).find();

        JTerm toMatch = services.getTermBuilder().parseTerm("\\forall int x; x + 1 > 0");

        MatchResultInfo mc = Objects.requireNonNull(
            matcher[2].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services),
            "Expected that " + findTerm + " matches " + toMatch + " but did not.");

        toMatch = services.getTermBuilder().parseTerm("\\forall int x; 1 + x > 0");

        mc = matcher[2].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services);
        assertNull(mc, "Expected that " + findTerm + " does not match " + toMatch + " but it did.");

    }

    @Test
    public void testMatchVarBindingTermNested() throws ParserException {
        JTerm findTerm = ((FindTaclet) taclet[3]).find();

        final String[] matchingFormulas = { "\\forall int x; \\forall int y; x + y > 0" };

        for (String fml : matchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);

            MatchResultInfo mc =
                Objects.requireNonNull(
                    matcher[3].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services),
                    "Expected that " + findTerm + " matches " + toMatch + " but did not.");
        }

        final String[] notMatchingFormulas = { "\\forall int x; \\forall int y; y + x > 0",
            "\\forall int x; \\forall int x; x + x > 0" };
        for (String fml : notMatchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);
            MatchResultInfo mc =
                matcher[3].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services);

            assertNull(mc,
                "Expected that " + findTerm + " does not match " + toMatch + " but it did.");
        }

    }

    @Test
    public void testMatchVarBindingTermHiding() throws ParserException {
        JTerm findTerm = ((FindTaclet) taclet[4]).find();

        final String[] matchingFormulas = { "\\forall int x; (x > 0  & \\forall int y; x + y > 0)",
            "\\forall int x; (x > 0  & \\forall int x; x + x > 0)" };

        for (String fml : matchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);

            MatchResultInfo mc =
                Objects.requireNonNull(
                    matcher[4].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services),
                    "Expected that " + findTerm + " matches " + toMatch + " but did not.");
        }

        final String[] notMatchingFormulas =
            { "\\forall int x; (x > 0  & \\forall int y; y + x > 0)", };
        for (String fml : notMatchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);
            MatchResultInfo mc =
                matcher[4].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services);

            assertNull(mc,
                "Expected that " + findTerm + " does not match " + toMatch + " but it did.");
        }

    }

    @Test
    public void testMatchVarBindingTermMoreHiding() throws ParserException {
        JTerm findTerm = ((FindTaclet) taclet[5]).find();

        final String[] matchingFormulas =
            { "\\forall int x; (x > 0  & \\forall int y; x + y > 0)" };

        for (String fml : matchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);

            MatchResultInfo mc =
                Objects.requireNonNull(
                    matcher[5].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services),
                    "Expected that " + findTerm + " matches " + toMatch + " but did not.");
        }

        final String[] notMatchingFormulas =
            { "\\forall int x; (x > 0  & \\forall int x; x + x > 0)",
                "\\forall int x; (x > 0  & \\forall int y; y + x > 0)", };
        for (String fml : notMatchingFormulas) {
            JTerm toMatch = services.getTermBuilder().parseTerm(fml);
            MatchResultInfo mc =
                matcher[5].matchFind(toMatch, EMPTY_MATCHCONDITIONS, services);

            assertNull(mc,
                "Expected that " + findTerm + " does not match " + toMatch + " but it did.");
        }
    }

}
