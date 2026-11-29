/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.file.Path;
import java.util.List;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Rewrites one suite's entries in the committed baseline from the latest statistics.
 *
 * <p>
 * This is a maintenance tool, not a gate: the module builds expose it as
 * {@code updateProofStatisticsBaseline}. The gate itself is a normal JUnit test.
 */
public final class ProofStatisticsBaselineUpdater {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(ProofStatisticsBaselineUpdater.class);

    private ProofStatisticsBaselineUpdater() {
    }

    /**
     * @param args {@code --suite <id> --statistics <dir> --baseline <file>}
     */
    public static void main(String[] args) {
        try {
            String suiteId = null;
            Path statistics = null;
            Path baselineFile = null;
            for (int i = 0; i < args.length; i++) {
                switch (args[i]) {
                    case "--suite" -> suiteId = value(args, ++i, args[i]);
                    case "--statistics" -> statistics = Path.of(value(args, ++i, args[i]));
                    case "--baseline" -> baselineFile = Path.of(value(args, ++i, args[i]));
                    default -> throw new IllegalArgumentException("unknown option: " + args[i]);
                }
            }
            if (suiteId == null || statistics == null || baselineFile == null) {
                throw new IllegalArgumentException(
                    "--suite, --statistics and --baseline are required");
            }

            ProofStatisticsSuite suite = ProofStatisticsSuite.fromId(suiteId);
            List<ProofStatistics> current =
                StatisticsCsv.collect(statistics, suite.filePattern());
            if (current.isEmpty()) {
                LOGGER.error("No statistics found under {} matching {}; refusing to clear the "
                    + "baseline", statistics, suite.filePattern());
                System.exit(1);
                return;
            }
            ProofStatisticsBaseline.load(baselineFile).withSuite(suite.id(), current)
                    .write(baselineFile);
            LOGGER.info("Updated {} for suite {} with {} rows", baselineFile, suite.id(),
                current.size());
        } catch (IllegalArgumentException e) {
            LOGGER.error("Invalid arguments: {}", e.getMessage());
            System.exit(2);
        } catch (IOException e) {
            LOGGER.error("Could not update the proof-statistics baseline: {}", e.getMessage(), e);
            System.exit(2);
        }
    }

    private static String value(String[] args, int index, String option) {
        if (index >= args.length) {
            throw new IllegalArgumentException("missing value for " + option);
        }
        return args[index];
    }
}
