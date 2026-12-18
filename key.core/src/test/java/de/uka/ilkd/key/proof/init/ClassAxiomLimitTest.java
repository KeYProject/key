/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;
import java.util.TreeMap;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests class axioms that depend on each other: the proof search stops, and the axioms do not
 * depend on the order of the methods.
 */
class ClassAxiomLimitTest {
    private static final int MAX_STEPS = 1000;

    private static boolean useJml;

    @BeforeAll
    static void enableJml() {
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
    }

    @ParameterizedTest
    @ValueSource(strings = {
        // the definition of a model method contains the invariant of another object
        """
                C next;
                //@ model boolean nextOk() { return next != null ==> \\invariant_for(next); }
                //@ invariant nextOk();
                //@ requires next != null; ensures \\invariant_for(next);
                void m() {}
                """,
        // the invariant contains a model method of another object, whose contract contains the
        // invariant
        """
                C next; int x;
                /*@ public model_behavior requires true; ensures \\result ==> x >= 0;
                  @ model boolean positive() { return x > 0; } @*/
                //@ invariant next != null ==> next.positive();
                //@ requires next != null; ensures next.x > 0;
                void m() {}
                """ })
    void provableContractIsProven(String members, @TempDir Path dir) throws Exception {
        assertTrue(prove(members, dir).closed());
    }

    @ParameterizedTest
    @ValueSource(strings = {
        // a cycle of definitions with the invariant of the same object
        """
                int x;
                //@ model boolean ok() { return \\invariant_for(this) && x > 0; }
                //@ invariant ok();
                //@ ensures x > 5;
                void m() {}
                """,
        // a cycle of represents clauses
        """
                int x;
                //@ model boolean empty; represents empty = !filled;
                //@ model boolean filled; represents filled = !empty && x > 0;
                //@ requires filled; ensures x > 5;
                void m() {}
                """,
        // a recursive definition that swaps the arguments
        """
                /*@ public model_behavior requires true;
                  @ helper static model boolean eq(int a, int b) { return a == b || eq(b, a); } @*/
                //@ requires eq(a, b); ensures a == 7;
                static void m(int a, int b) {}
                """,
        // a cycle with a contract that contains the invariant of another object
        """
                C next; int x;
                /*@ public model_behavior
                  @   requires next != null ==> \\invariant_for(next);
                  @   ensures \\result ==> x > 0;
                  @ model boolean ok() { return x > 0 && (next != null ==> next.x > 0); } @*/
                //@ invariant ok();
                //@ requires next != null && \\invariant_for(next); ensures next.x > 5;
                void m() {}
                """ })
    void proofSearchStops(String members, @TempDir Path dir) throws Exception {
        final Proof proof = prove(members, dir);
        assertFalse(proof.closed());
        assertTrue(proof.countNodes() < MAX_STEPS, () -> proof.countNodes() + " nodes");
    }

    @Test
    void axiomsDoNotDependOnOrderOfMethods(@TempDir Path dir) throws Exception {
        final String even =
            "//@ helper static model boolean even(\\bigint n) { return n == 0 || odd(n - 1); }\n";
        final String odd =
            "//@ helper static model boolean odd(\\bigint n) { return n != 0 && even(n - 1); }\n";
        final String m = "//@ ensures false;\nvoid m() {}\n";
        assertEquals(axioms(prove(even + odd + m, dir)), axioms(prove(odd + even + m, dir)));
    }

    /** Returns the definition axioms of the class C by name. */
    private static Map<String, String> axioms(Proof proof) {
        final Map<String, String> result = new TreeMap<>();
        for (NoPosTacletApp app : proof.openGoals().head().indexOfTaclets().allNoPosTacletApps()) {
            final String name = app.taclet().name().toString();
            if (name.startsWith("Definition_axiom_for_") && name.endsWith("_in_C")) {
                result.put(name, app.taclet().toString());
            }
        }
        assertEquals(2, result.size());
        return result;
    }

    /** Tries to prove the contract of the method {@code m} of a class C. */
    private static Proof prove(String members, Path dir) throws Exception {
        final Path file = dir.resolve("C.java");
        Files.writeString(file, "final class C {\n" + members
                .replace("C next;", "/*@ nullable @*/ C next;")
            + "}\n");
        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            final var contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("m"))
                    .findFirst().orElseThrow();
            final Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            final ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.setMaxRuleApplications(MAX_STEPS);
            starter.start();
            return proof;
        }
    }
}
