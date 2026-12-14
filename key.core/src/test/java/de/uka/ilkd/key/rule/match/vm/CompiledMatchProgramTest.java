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
import org.key_project.prover.rules.matcher.vm.MatchProgram;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Unit tests for the cursor-free compiled find-matcher built by the match-plan framework
 * ({@link JavaMatchPlanBuilder#compiledProgram}), the compiled counterpart of
 * {@link VMTacletMatcherTest} (which covers the interpreter). For the same taclets and the same
 * matching / non-matching terms it asserts that the compiled matcher produces the expected result
 * -- success with the expected schema-variable instantiations, and {@code null} on the failure
 * cases -- so the compiled path is checked against explicit expectations.
 *
 * <p>
 * Coverage focuses on term-level matching (propositional / function patterns) and, importantly,
 * {@link #compiledBoundVariableMatching() bound variables} (quantifiers / renaming), which the
 * compiler handles cursor-free.
 */
// JUnit creates the test state per test (@BeforeEach/@BeforeAll); the Initialization
// Checker cannot see that lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class CompiledMatchProgramTest {

    private static final MatchResultInfo EMPTY = MatchConditions.EMPTY_MATCHCONDITIONS;

    private static Services services;
    private static FindTaclet propositional; // taclet_match_rule_1: phi & psi
    private static FindTaclet function; // taclet_match_rule_2: f(...)
    private static FindTaclet binder; // taclet_match_rule_3: \forall x; ...

    @BeforeAll
    public static void init() {
        final ProofAggregate pa = HelperClassForTests.parse(
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("tacletmatch")
                    .resolve("tacletMatch1.key"));
        final Proof proof =
            Objects.requireNonNull(pa.getFirstProof(), "the archive has the test proof");
        services = proof.getServices();
        propositional = findTaclet(proof, "taclet_match_rule_1");
        function = findTaclet(proof, "taclet_match_rule_2");
        binder = findTaclet(proof, "taclet_match_rule_3");
    }

    private static FindTaclet findTaclet(Proof proof, String name) {
        final Taclet t = Objects
                .requireNonNull(proof.getInitConfig(), "the proof has an init config")
                .lookupActiveTaclet(new Name(name));
        assertTrue(t instanceof FindTaclet, name + " must be a find taclet");
        return (FindTaclet) Objects.requireNonNull(t, name + " must be a find taclet");
    }

    /** compiles the find expression; the taclets here are all within the framework's coverage. */
    private static MatchProgram compile(FindTaclet t) {
        final MatchProgram p = JavaMatchPlanBuilder.compiledProgram(t.find());
        assertNotNull(p, "find pattern of " + t.name() + " was expected to compile");
        return p;
    }

    // returns null if the term does not match
    private @Nullable MatchResultInfo match(MatchProgram p, String term) throws ParserException {
        return p.match(services.getTermBuilder().parseTerm(term), EMPTY, services);
    }

    @Test
    public void compiledPropositionalMatching() throws ParserException {
        final MatchProgram p = compile(propositional);

        final JTerm toMatch = services.getTermBuilder().parseTerm("A & B");
        final MatchResultInfo mc = Objects.requireNonNull(p.match(toMatch, EMPTY, services),
            "compiled matcher should match A & B");
        assertSame(toMatch.sub(0),
            Objects.requireNonNull(mc.getInstantiations().lookupValue(new Name("phi")),
                "phi is instantiated"));
        assertSame(toMatch.sub(1),
            Objects.requireNonNull(mc.getInstantiations().lookupValue(new Name("psi")),
                "psi is instantiated"));

        for (String matching : new String[] { "(!A | (A<->B)) & B", "A & (B & A)",
            "(\\forall int x; x>=0) & A" }) {
            Objects.requireNonNull(match(p, matching),
                "compiled matcher should match " + matching);
        }
        // failure cases
        for (String nonMatching : new String[] { "A | (B & A)", "A",
            "\\forall int x;(x>=0 & A)" }) {
            assertNull(match(p, nonMatching), "compiled matcher should not match " + nonMatching);
        }
    }

    @Test
    public void compiledFunctionMatching() throws ParserException {
        final MatchProgram p = compile(function);

        for (String matching : new String[] { "f(1, 1, 2)", "f(c, c, d)" }) {
            Objects.requireNonNull(match(p, matching),
                "compiled matcher should match " + matching);
        }
        // failure cases: wrong shape / different head symbol / repeated-SV mismatch
        for (String nonMatching : new String[] { "f(1,2,1)", "g(1,1,2)", "h(1,1)", "c",
            "z(1,1,1,1)", "f(c,d,c)" }) {
            assertNull(match(p, nonMatching), "compiled matcher should not match " + nonMatching);
        }
    }

    @Test
    public void compiledBoundVariableMatching() throws ParserException {
        final MatchProgram p = compile(binder);

        Objects.requireNonNull(match(p, "\\forall int x; x + 1 > 0"),
            "compiled matcher should match the bound-variable pattern");
        // failure case: the body shape differs (1 + x rather than x + 1)
        assertNull(match(p, "\\forall int x; 1 + x > 0"),
            "compiled matcher should not match a differing bound-variable body");
    }
}
