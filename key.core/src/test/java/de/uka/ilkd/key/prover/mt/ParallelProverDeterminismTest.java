/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.mt;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.prover.impl.ParallelProver;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.helper.FindResources;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Regression test that the sequential prover and the 1-worker parallel prover construct the
 * <em>identical</em> proof. With a single worker there are no races, so any difference between the
 * two provers is a pure function of the goal hand-out order — which must not influence the proof,
 * because every cost input is supposed to be local to a goal's branch. Differences here have
 * historically been caused by shared caches leaking cross-goal state into rule selection (e.g. the
 * polarity-blind {@link de.uka.ilkd.key.proof.TermTacletAppIndexCacheSet} entries that made
 * candidate reporting depend on which goal indexed a term first), which under multiple workers
 * turns into run-to-run nondeterminism of the proof shape.
 */
// The settings snapshot is taken in @BeforeAll; the Initialization Checker cannot see the
// JUnit lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class ParallelProverDeterminismTest {

    /**
     * Small examples for which sequential and 1-worker proofs are identical, node for node.
     * (The larger variance-benchmark examples agree as well — SimplifiedLinkedList.remove is
     * pinned node-identical by MtDeterminismCiTest — but are too expensive for a unit test, so
     * this list guards the fast examples against regressions.)
     */
    private static final String[] PROOFS = {
        "heap/block_contracts/Simple__add.key",
        "heap/block_contracts/Simple__addAbsoluteValues.key",
        "heap/block_contracts/Simple__addWithJump.key",
        "heap/block_contracts/Simple__addWithTwoBlockContracts.key",
        "heap/block_contracts/Simple__getLength.key",
        "heap/block_contracts/Simple__square.key",
        "heap/block_contracts/Simple__unnecessaryBlockContract.key",
        "heap/block_contracts/Simple__unnecessaryLoopInvariant.key",
    };

    private static final int MAX_STEPS = 20000;

    private static String settingsBaseline;
    private static @Nullable String oldParallel;
    private static @Nullable String oldThreads;

    @BeforeAll
    static void rememberEnvironment() {
        settingsBaseline = ProofSettings.DEFAULT_SETTINGS.settingsToString();
        oldParallel = System.getProperty(ParallelProver.PARALLEL_PROPERTY);
        oldThreads = System.getProperty(ParallelProver.THREADS_PROPERTY);
    }

    @AfterAll
    static void restoreEnvironment() {
        restoreProperty(ParallelProver.PARALLEL_PROPERTY, oldParallel);
        restoreProperty(ParallelProver.THREADS_PROPERTY, oldThreads);
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(settingsBaseline);
    }

    // the previous value is null when the property was not set before the test
    @SuppressWarnings("clear.system.property")
    private static void restoreProperty(String key, @Nullable String value) {
        if (value == null) {
            System.clearProperty(key);
        } else {
            System.setProperty(key, value);
        }
    }

    @Test
    void sequentialAndOneWorkerProofsAreIdentical() throws Exception {
        final Path examples = Objects.requireNonNull(FindResources.getExampleDirectory(),
            "examples directory not found");

        for (final String rel : PROOFS) {
            final Path file = examples.resolve(rel);
            final KeYEnvironment<?> seqEnv = prove(file, 0);
            final KeYEnvironment<?> w1Env = prove(file, 1);
            try {
                final Proof seq =
                    Objects.requireNonNull(seqEnv.getLoadedProof(), "the proof must be loaded");
                final Proof w1 =
                    Objects.requireNonNull(w1Env.getLoadedProof(), "the proof must be loaded");
                assertTrue(seq.closed(), rel + ": sequential proof did not close");
                assertTrue(w1.closed(), rel + ": 1-worker proof did not close");
                assertEquals(seq.countNodes(), w1.countNodes(),
                    rel + ": proof sizes differ between sequential and 1-worker prover");
                assertTreesEqual(rel,
                    Objects.requireNonNull(seq.root(), "the proof has a root node"),
                    Objects.requireNonNull(w1.root(), "the proof has a root node"), "");
            } finally {
                seqEnv.dispose();
                w1Env.dispose();
            }
        }
    }

    /**
     * Assert both proof trees applied the same rule at the same position at every tree path, and
     * that the resulting sequents are term-identical -- including all fresh names. Name-level
     * identity holds because every fresh name is a pure function of the goal-local branch state
     * (#3851); a regression here means some name source became scheduling- or order-dependent
     * again (historically: per-worker allocator tags, the temporary-name counter behind
     * block/loop-contract remembrance variables).
     */
    private static void assertTreesEqual(String proof, Node a, Node b, String path) {
        assertEquals(ruleName(a), ruleName(b),
            proof + ": different rule at tree path [" + path + "]");
        assertEquals(position(a), position(b),
            proof + ": rule " + ruleName(a) + " applied at different positions at tree path ["
                + path + "]");
        assertEquals(a.sequent().toString(), b.sequent().toString(),
            proof + ": sequents differ (incl. names) at tree path [" + path + "]");
        assertEquals(a.childrenCount(), b.childrenCount(),
            proof + ": different branching at tree path [" + path + "]");
        for (int i = 0; i < a.childrenCount(); i++) {
            assertTreesEqual(proof, a.child(i), b.child(i),
                path.isEmpty() ? Integer.toString(i) : path + "." + i);
        }
    }

    private static String ruleName(Node n) {
        final RuleApp app = n.getAppliedRuleApp();
        return app == null ? "<none>" : app.rule().name().toString();
    }

    /** Structural, name-independent position: antec/succ + path in the focus term. */
    private static String position(Node n) {
        final RuleApp app = n.getAppliedRuleApp();
        if (app == null) {
            return "-";
        }
        final PosInOccurrence pio = app.posInOccurrence();
        if (pio == null) {
            return "-";
        }
        return (pio.isInAntec() ? "antec " : "succ ") + pio.posInTerm();
    }

    private static KeYEnvironment<?> prove(Path file, int workers) throws Exception {
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(settingsBaseline);
        if (workers == 0) {
            System.setProperty(ParallelProver.PARALLEL_PROPERTY, "false");
            MtSwitch.assertSingleThreaded();
        } else {
            System.setProperty(ParallelProver.PARALLEL_PROPERTY, "true");
            System.setProperty(ParallelProver.THREADS_PROPERTY, Integer.toString(workers));
            MtSwitch.assertParallelActive(workers);
        }
        final KeYEnvironment<?> env = KeYEnvironment.load(file);
        final ProofStarter starter = new ProofStarter(false);
        starter.init(Objects.requireNonNull(env.getLoadedProof(), "the proof must be loaded"));
        starter.setMaxRuleApplications(MAX_STEPS);
        starter.start();
        return env;
    }
}
