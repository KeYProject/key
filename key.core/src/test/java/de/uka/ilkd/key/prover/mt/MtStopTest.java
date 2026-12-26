/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.mt;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;
import java.util.stream.Collectors;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.prover.impl.ParallelProver;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.util.helper.FindResources;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Regression test for the GUI freeze when the user stops a running multi-core auto-mode.
 *
 * <p>
 * Stopping auto mode interrupts the background thread running {@link ParallelProver#start}. The
 * bug:
 * the listener suspension (which detaches the Swing proof-tree listeners for the duration of the
 * run)
 * is a try-with-resources resource and was therefore restored <em>before</em> the worker pool was
 * shut down, and the shutdown did not wait for the workers. So {@code start()} returned while a
 * worker was still mid-step; that worker then delivered a {@code proofExpanded} event into the
 * now-live Swing {@code GUIProofTreeModel} off the EDT and deadlocked against it (the EDT held the
 * AWT tree lock and wanted the model monitor; the worker held the model monitor and wanted the AWT
 * tree lock).
 *
 * <p>
 * This headless test cannot involve Swing, so it asserts the invariant whose violation enabled the
 * deadlock: once {@code start()} returns after an interrupt, <em>no</em> parallel worker thread is
 * still alive. The fix waits for the pool to terminate while the listeners are still suspended, so
 * the property holds and the GUI listeners are only re-attached once the proof is quiescent.
 *
 */
// The settings snapshot is taken in @BeforeAll; the Initialization Checker cannot see the
// JUnit lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class MtStopTest {

    /**
     * Loading the example applies its embedded settings to the global
     * {@link ProofSettings#DEFAULT_SETTINGS}; snapshot and restore them so they do not leak into
     * tests run later in the same JVM.
     */
    private static String settingsSnapshot;

    @BeforeAll
    static void snapshotSettings() {
        settingsSnapshot = ProofSettings.DEFAULT_SETTINGS.settingsToString();
    }

    @AfterAll
    static void restoreSettings() {
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(settingsSnapshot);
    }

    @Test
    @Timeout(120)
    void interruptingTheRunLeavesNoWorkerAliveWhenStartReturns() throws Exception {
        // A real, sizeable proof so the run is still going when we interrupt it ~400 ms in.
        final Path examples = Objects.requireNonNull(FindResources.getExampleDirectory(),
            "examples directory not found");
        Path keyFile = examples.resolve("standard_key/java_dl/symmArray.key");
        Assumptions.assumeTrue(Files.exists(keyFile), "symmArray example missing");

        String prevEnabled = System.getProperty(ParallelProver.PARALLEL_PROPERTY);
        String prevThreads = System.getProperty(ParallelProver.THREADS_PROPERTY);
        System.setProperty(ParallelProver.PARALLEL_PROPERTY, "true");
        System.setProperty(ParallelProver.THREADS_PROPERTY, "4");
        MtSwitch.assertMultiWorkerActive();

        KeYEnvironment<?> env = KeYEnvironment.load(keyFile);
        try {
            Proof proof =
                Objects.requireNonNull(env.getLoadedProof(), "the proof must have been loaded");
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);

            AtomicReference<@Nullable Throwable> failure = new AtomicReference<>();
            Thread driver = new Thread(() -> {
                try {
                    starter.start();
                } catch (Throwable t) {
                    failure.set(t);
                }
            }, "mt-stop-driver");
            driver.start();

            // Interrupt only once the parallel run is observably underway, so the stop lands
            // mid-run rather than (on a fast JVM) after the run has already finished -- which would
            // make the invariant below vacuous. isMultiThreadedRunActive() reports whether any
            // proof in this JVM has a multi-worker run (ParallelProver.enterWorkerScope
            // registers the proof, the scope's close deregisters it); the registry is a
            // ConcurrentHashMap, so polling it from here is race-free.
            // JUnit runs these tests sequentially, so no other run can flip the marker
            // concurrently.
            boolean sawRunActive = false;
            long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(30);
            while (System.nanoTime() < deadline && driver.isAlive()) {
                if (ParallelProver.isMultiThreadedRunActive()) {
                    sawRunActive = true;
                    break;
                }
                Thread.sleep(5);
            }
            assertTrue(sawRunActive,
                "parallel run never became active; the stop test would be vacuous");
            // Let a worker get past scope-entry and into an actual rule step before stopping it the
            // way SwingWorker.cancel(true) does, so the interrupt lands while work is in flight.
            Thread.sleep(100);
            driver.interrupt();

            driver.join(60_000);
            assertFalse(driver.isAlive(),
                "start() did not return within 60s after interrupt (hang)");

            // The interrupted stop must wind down cleanly: a crash on that path surfaced in the
            // driver thread would otherwise be silently swallowed and the test would still pass.
            @Nullable
            Throwable driverFailure = failure.get();
            assertTrue(driverFailure == null,
                "the driver thread failed on the interrupted-stop path: " + driverFailure);

            // The invariant: start() must not return until every worker has stopped, otherwise a
            // lingering worker can deliver proof-tree events into the re-attached Swing listeners.
            // start() waits for pool TERMINATION (all tasks completed), but the last pool thread
            // can still be an instant away from actually dying, so give the thread-liveness scan a
            // short grace period before declaring a leak.
            List<String> live = liveWorkerThreads();
            long liveDeadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(5);
            while (!live.isEmpty() && System.nanoTime() < liveDeadline) {
                Thread.sleep(10);
                live = liveWorkerThreads();
            }
            assertTrue(live.isEmpty(),
                "parallel worker(s) still alive after start() returned: " + live);

            // Non-vacuity backstop: the run committed real work before it was stopped. Safe to read
            // the tree now -- every worker has terminated (asserted above), so countNodes() no
            // longer races a concurrent commitRuleApp.
            assertTrue(proof.countNodes() > 1,
                "the run applied no rule before the interrupt; the stop test is vacuous");
        } finally {
            env.dispose();
            restore(ParallelProver.PARALLEL_PROPERTY, prevEnabled);
            restore(ParallelProver.THREADS_PROPERTY, prevThreads);
        }
    }

    private static List<String> liveWorkerThreads() {
        return Thread.getAllStackTraces().keySet().stream().filter(Thread::isAlive)
                .map(Thread::getName).filter(n -> n.startsWith("key-prover-"))
                .collect(Collectors.toList());
    }

    // the previous value is null when the property was not set before the test
    @SuppressWarnings("clear.system.property") // only test-local keys
    private static void restore(String key, @Nullable String previous) {
        if (previous == null) {
            System.clearProperty(key);
        } else {
            System.setProperty(key, previous);
        }
    }
}
