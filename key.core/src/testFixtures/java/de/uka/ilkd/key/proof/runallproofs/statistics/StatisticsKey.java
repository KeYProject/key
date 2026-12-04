/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.util.List;
import java.util.Map;
import java.util.TreeMap;

/**
 * Computes machine-independent keys for statistics rows.
 */
public final class StatisticsKey {

    private StatisticsKey() {
    }

    /**
     * Normalizes a statistics row name so the same proof file gets the same key on different
     * checkouts and operating systems.
     *
     * @param rawName the name column of a statistics row
     * @return a name relative to a stable root, or the plain file name as a fallback
     */
    public static String normalize(String rawName) {
        String name = rawName.replace('\\', '/');
        if (name.startsWith("examples/")) {
            return name;
        }
        for (String marker : List.of("/examples/", "/src/test/resources/", "/testcase/")) {
            int index = name.lastIndexOf(marker);
            if (index >= 0) {
                return name.substring(index + 1);
            }
        }
        int slash = name.lastIndexOf('/');
        return slash >= 0 ? name.substring(slash + 1) : name;
    }

    /**
     * Indexes rows by their normalized name. Repeated keys are merged by summing their
     * complexity: a collection may intentionally run the same key file in two groups, and
     * summing keeps an accidental duplicate visible as growth instead of hiding it.
     *
     * @param records the rows to index
     * @return a sorted map from normalized name to merged statistics
     */
    public static Map<String, ProofStatistics> index(List<ProofStatistics> records) {
        Map<String, ProofStatistics> result = new TreeMap<>();
        for (ProofStatistics record : records) {
            String key = normalize(record.name());
            result.merge(key, withName(record, key), StatisticsKey::sum);
        }
        return result;
    }

    private static ProofStatistics withName(ProofStatistics record, String name) {
        return new ProofStatistics(name, record.totalRuleApps(), record.nodes(),
            record.branches(), record.overallTimeMillis(), record.automodeTimeMillis(),
            record.memoryKb(), record.closed());
    }

    private static ProofStatistics sum(ProofStatistics left, ProofStatistics right) {
        return new ProofStatistics(left.name(), left.totalRuleApps() + right.totalRuleApps(),
            left.nodes() + right.nodes(), left.branches() + right.branches(),
            left.overallTimeMillis() + right.overallTimeMillis(),
            left.automodeTimeMillis() + right.automodeTimeMillis(),
            left.memoryKb() + right.memoryKb(), left.closed() && right.closed());
    }
}
