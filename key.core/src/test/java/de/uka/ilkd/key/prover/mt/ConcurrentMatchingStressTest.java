/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.mt;

import java.net.URL;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.prover.impl.ParallelProver;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Stress test for the goal-level parallel prover once rule selection runs <em>outside</em> the
 * commit lock (i.e. matching/cost truly run concurrently). A correctness bug there is typically
 * nondeterministic, so a single run is not enough: this repeats high-worker-count proofs many times
 * and asserts each one still closes and stays equivalent (modulo branch order) to the
 * single-threaded proof.
 *
 * <p>
 * The problems chosen each stress a different concurrent surface: {@code prop_split} (independent
 * branches), {@code fol_split_skolem} (concurrent fresh-name minting across branches), and
 * {@code arith_poly} (the eviction/history-sensitive arithmetic caches).
 *
 */
// The settings snapshot is taken in @BeforeAll; the Initialization Checker cannot see the
// JUnit lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class ConcurrentMatchingStressTest {

    private static final int WORKERS = 8;
    private static final int ITERATIONS = 30;

    /**
     * Loading a .key file applies its embedded settings to the global
     * {@link ProofSettings#DEFAULT_SETTINGS}; snapshot and restore them so they neither leak into
     * tests run later in the same JVM nor differ between the repetitions here.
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

    @ParameterizedTest(name = "stress {0}")
    @ValueSource(strings = { "prop_split.key", "fol_split_skolem.key", "arith_poly.key" })
    void repeatedMultiWorkerRunsStayEquivalent(String file) throws Exception {
        String prevEnabled = System.getProperty(ParallelProver.PARALLEL_PROPERTY);
        String prevThreads = System.getProperty(ParallelProver.THREADS_PROPERTY);
        try {
            ProofFingerprint baseline = prove(file, false);
            assertTrue(baseline.closed, () -> file + " did not close single-threaded");

            for (int i = 0; i < ITERATIONS; i++) {
                ProofFingerprint parallel = prove(file, true);
                final int iter = i;
                assertTrue(parallel.closed,
                    () -> file + " did not close on parallel iteration " + iter + ": " + parallel);
                assertTrue(baseline.equalsModuloOrder(parallel),
                    () -> file + " diverged on parallel iteration " + iter + ":\n  baseline="
                        + baseline + "\n  parallel=" + parallel);
            }
        } finally {
            restore(ParallelProver.PARALLEL_PROPERTY, prevEnabled);
            restore(ParallelProver.THREADS_PROPERTY, prevThreads);
        }
    }

    private static ProofFingerprint prove(String file, boolean parallel) throws Exception {
        // Pin the property in BOTH directions: with an inherited -Dkey.prover.parallel=true the
        // single-threaded baseline would otherwise silently run multi-core, making the MT-vs-SC
        // comparison vacuous.
        System.setProperty(ParallelProver.PARALLEL_PROPERTY, Boolean.toString(parallel));
        if (parallel) {
            System.setProperty(ParallelProver.THREADS_PROPERTY, Integer.toString(WORKERS));
        }
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(settingsSnapshot);
        URL url = ConcurrentMatchingStressTest.class
                .getResource("/de/uka/ilkd/key/prover/mt/equiv/" + file);
        Path keyFile =
            Paths.get(Objects.requireNonNull(url, "the corpus file must be on the classpath")
                    .toURI());
        KeYEnvironment<?> env =
            KeYEnvironment.load(JavaProfile.getDefaultInstance(), keyFile, null, null, null, true);
        try {
            Proof proof =
                Objects.requireNonNull(env.getLoadedProof(), "the proof must have been loaded");
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();
            return ProofFingerprint.of(proof);
        } finally {
            env.dispose();
        }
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
