/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Rewrites one suite's entries in the committed baseline from the latest statistics.
 *
 * <p>
 * This is a maintenance tool, not a gate: the module builds expose it as
 * {@code updateProofStatisticsBaseline}. The gate itself is a normal JUnit test. Removing proofs
 * or adding/making proofs open requires an explicit option so an aborted or broken run cannot
 * silently weaken the baseline.
 */
public final class ProofStatisticsBaselineUpdater {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(ProofStatisticsBaselineUpdater.class);

    private ProofStatisticsBaselineUpdater() {
    }

    /**
     * @param args {@code --suite <id> --statistics <dir> --baseline <file>} and optionally
     *        {@code --allow-removed} and {@code --allow-open}
     */
    public static void main(String[] args) {
        try {
            String suiteId = null;
            Path statistics = null;
            Path baselineFile = null;
            boolean allowRemoved = false;
            boolean allowOpen = false;
            for (int i = 0; i < args.length; i++) {
                switch (args[i]) {
                    case "--suite" -> suiteId = value(args, ++i, args[i]);
                    case "--statistics" -> statistics = Path.of(value(args, ++i, args[i]));
                    case "--baseline" -> baselineFile = Path.of(value(args, ++i, args[i]));
                    case "--allow-removed" -> allowRemoved = true;
                    case "--allow-open" -> allowOpen = true;
                    default -> throw new IllegalArgumentException("unknown option: " + args[i]);
                }
            }
            if (suiteId == null || statistics == null || baselineFile == null) {
                throw new IllegalArgumentException(
                    "--suite, --statistics and --baseline are required");
            }

            update(ProofStatisticsSuite.fromId(suiteId), statistics, baselineFile, allowRemoved,
                allowOpen);
        } catch (IllegalArgumentException e) {
            LOGGER.error("Invalid arguments: {}", e.getMessage());
            System.exit(2);
        } catch (IOException e) {
            LOGGER.error("Could not update the proof-statistics baseline: {}", e.getMessage(), e);
            System.exit(1);
        }
    }

    /**
     * Replaces one suite's rows in the baseline with the given run's statistics.
     *
     * @param suite the suite to update
     * @param statistics the directory containing exactly one statistics file for the suite
     * @param baselineFile the committed baseline
     * @param allowRemoved whether proofs missing from the current run may be dropped
     * @param allowOpen whether proofs that are new or newly open may be stored as open
     * @throws IOException if the statistics cannot be read, several files match, the run is empty,
     *         or a removal/open proof would be accepted without its explicit option
     */
    public static void update(ProofStatisticsSuite suite, Path statistics, Path baselineFile,
            boolean allowRemoved, boolean allowOpen) throws IOException {
        List<ProofStatistics> current = StatisticsCsv.collect(statistics, suite.filePattern());
        if (current.isEmpty()) {
            throw new IOException("No statistics found under " + statistics + " matching "
                + suite.filePattern() + "; refusing to clear the baseline");
        }
        Map<String, ProofStatistics> indexed = StatisticsKey.index(current);
        ProofStatisticsBaseline baseline = ProofStatisticsBaseline.load(baselineFile);
        Map<String, ProofStatisticsBaseline.Entry> previous = new HashMap<>();
        for (ProofStatisticsBaseline.Entry entry : baseline.entries(suite.id())) {
            previous.put(entry.name(), entry);
        }

        if (!allowRemoved) {
            List<String> removed = previous.keySet().stream()
                    .filter(name -> !indexed.containsKey(name)).sorted().toList();
            if (!removed.isEmpty()) {
                throw new IOException("Refusing to remove " + removed.size()
                    + " proof(s) from the " + suite.id()
                    + " baseline (for example " + removed.get(0)
                    + "); pass --allow-removed to accept a deleted or renamed proof");
            }
        }
        if (!allowOpen) {
            List<String> newlyOpen = indexed.values().stream()
                    .filter(proof -> !proof.closed())
                    .filter(proof -> {
                        ProofStatisticsBaseline.Entry old = previous.get(proof.name());
                        return old == null || old.closed();
                    }).map(ProofStatistics::name).sorted().toList();
            if (!newlyOpen.isEmpty()) {
                throw new IOException("Refusing to store " + newlyOpen.size()
                    + " new or newly open proof(s) in the " + suite.id() + " baseline (for example "
                    + newlyOpen.get(0)
                    + "); pass --allow-open to accept a proof that failed to close");
            }
        }

        baseline.withSuite(suite.id(), current).write(baselineFile);
        LOGGER.info("Updated {} for suite {} with {} rows", baselineFile, suite.id(),
            current.size());
    }

    private static String value(String[] args, int index, String option) {
        if (index >= args.length) {
            throw new IllegalArgumentException("missing value for " + option);
        }
        return args[index];
    }
}
