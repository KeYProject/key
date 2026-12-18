/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Iterator;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests when the strategy replaces a limited observer term by the unlimited one (rule set
 * {@code unlimitObserver}).
 */
class UnlimitObserverTest {
    private static final int MAX_STEPS = 20000;

    /**
     * The invariant contains the model method {@code positive}. The contract of
     * {@code positive} contains the invariant, so the class axioms limit {@code positive}.
     * The axioms of the model method contain no limited observer.
     */
    private static final String COUNTER = """
            class Counter {
                int x;

                //@ model boolean positive() { return x > 0; }

                //@ invariant positive();

                //@ ensures true;
                Counter() { x = 1; }

                //@ ensures \\result > 0;
                int get() { return x; }

                /*@ requires \\invariant_for(this);
                  @ ensures positive();
                  @ assignable \\strictly_nothing;
                  @*/
                /*@ helper @*/ void positiveHolds() {}
            }
            """;

    /** The invariant is recursive. */
    private static final String NODE = """
            class Node {
                /*@ nullable @*/ Node next;
                int val;

                //@ invariant val >= 0;
                //@ invariant next != null ==> \\invariant_for(next);

                //@ requires n != null;
                //@ ensures true;
                void setNext(Node n) { next = n; }
            }
            """;

    /** The invariant is recursive through a model method. */
    private static final String INDIRECT_NODE = """
            final class IndirectNode {
                /*@ nullable @*/ IndirectNode next;

                //@ model boolean nextOk() { return next != null ==> \\invariant_for(next); }

                //@ invariant nextOk();

                //@ requires n != null;
                //@ ensures true;
                void setNext(IndirectNode n) { next = n; }
            }
            """;

    private static Configuration proofSettings;
    private static boolean useJml;

    @BeforeAll
    static void enableJml() {
        proofSettings = ProofSettings.DEFAULT_SETTINGS.asConfiguration();
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(new StrategyProperties());
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofSettings.DEFAULT_SETTINGS.readSettings(proofSettings);
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
    }

    /** The limited model method is a term of the succedent. */
    @Test
    void constructorEstablishesInvariantWithLimitedModelMethod(@TempDir Path dir)
            throws Exception {
        final Proof proof = prove("Counter", COUNTER, "Counter::Counter()", dir, false);
        assertTrue(proof.closed(), () -> "Open goals: " + proof.openGoals());
        assertEquals(1, countUnlimitApplications(proof));
    }

    /**
     * The limited model method is a term of an equation of the antecedent and its definition
     * is relevant.
     */
    @Test
    void methodUsesInvariantWithLimitedModelMethod(@TempDir Path dir) throws Exception {
        final Proof proof = prove("Counter", COUNTER, "Counter::get()", dir, false);
        assertTrue(proof.closed(), () -> "Open goals: " + proof.openGoals());
        assertEquals(1, countUnlimitApplications(proof));
    }

    /**
     * A taclet limits the model method of the postcondition. The limited model method of the
     * invariant is then equal to it and is not replaced. The class axioms are switched off, so
     * the proof closes only by this equation.
     */
    @Test
    void limitedModelMethodOfLimitTacletIsKept(@TempDir Path dir) throws Exception {
        final Proof proof = prove("Counter", COUNTER, "Counter::positiveHolds()", dir, true);
        assertTrue(proof.closed(), () -> "Open goals: " + proof.openGoals());
        assertEquals(0, countUnlimitApplications(proof));
    }

    /**
     * The limited invariant of the next node is a formula of the succedent and cannot be
     * proven. It is not replaced, because the axioms of the invariant contain the limited
     * invariant.
     */
    @Test
    void recursiveInvariantIsNotUnlimited(@TempDir Path dir) throws Exception {
        final Proof proof = prove("Node", NODE, "Node::setNext(Node)", dir, false);
        assertFalse(proof.closed());
        assertEquals(0, countUnlimitApplications(proof));
        assertTrue(proof.countNodes() < MAX_STEPS,
            () -> "The proof search did not stop: " + proof.countNodes() + " nodes");
    }

    /**
     * The limited model method of the antecedent is replaced, because its definition is relevant.
     * The limited invariant of the next node is not replaced.
     */
    @Test
    void indirectlyRecursiveInvariantIsNotUnlimited(@TempDir Path dir)
            throws Exception {
        final Proof proof =
            prove("IndirectNode", INDIRECT_NODE, "IndirectNode::setNext(", dir, false);
        assertFalse(proof.closed());
        assertTrue(countUnlimitApplications(proof, "unlimit_IndirectNode_nextOk") > 0);
        assertEquals(0, countUnlimitApplications(proof, "unlimit_java_lang_Object_inv"));
        assertTrue(proof.countNodes() < MAX_STEPS,
            () -> "The proof search did not stop: " + proof.countNodes() + " nodes");
    }

    /**
     * Proves the contract whose name contains the given text.
     *
     * @param classAxiomsOff whether class axioms are switched off
     */
    private static Proof prove(String className, String source, String contractName, Path dir,
            boolean classAxiomsOff) throws Exception {
        final Path file = dir.resolve(className + ".java");
        Files.writeString(file, source);
        final KeYEnvironment<?> env = KeYEnvironment.load(file);
        try {
            final var contract = env.getProofContracts().stream()
                    .filter(c -> c.getName().contains(contractName))
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no contract for " + contractName));
            final Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            if (classAxiomsOff) {
                final var properties =
                    proof.getSettings().getStrategySettings().getActiveStrategyProperties();
                properties.setProperty(StrategyProperties.CLASS_AXIOM_OPTIONS_KEY,
                    StrategyProperties.CLASS_AXIOM_OFF);
                proof.setActiveStrategy(
                    proof.getActiveStrategyFactory().create(proof, properties));
            }
            final ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.setMaxRuleApplications(MAX_STEPS);
            starter.start();
            return proof;
        } finally {
            env.dispose();
        }
    }

    /** Returns the number of applications of taclets that unlimit an observer. */
    private static int countUnlimitApplications(Proof proof) {
        return countUnlimitApplications(proof, "unlimit_");
    }

    /** Returns the number of applications of taclets whose name has the given prefix. */
    private static int countUnlimitApplications(Proof proof, String prefix) {
        int result = 0;
        final Iterator<Node> nodes = proof.root().subtreeIterator();
        while (nodes.hasNext()) {
            final var app = nodes.next().getAppliedRuleApp();
            if (app != null && app.rule().name().toString().startsWith(prefix)) {
                result++;
            }
        }
        return result;
    }
}
