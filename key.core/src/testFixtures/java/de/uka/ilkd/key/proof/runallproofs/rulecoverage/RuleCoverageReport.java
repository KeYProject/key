/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.stream.Stream;

import org.jspecify.annotations.NullMarked;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Aggregate rule-coverage report merged from per-proof fragments.
 *
 * @param universe all defined rules keyed by their rule key
 * @param totalCounts summed number of applications per rule key
 * @param proofsUsing number of fragments in which each rule key was applied
 * @param perProof rule application counts per proof id
 */
@NullMarked
public record RuleCoverageReport(Map<String, RuleDefinition> universe,
        Map<String, Integer> totalCounts, Map<String, Integer> proofsUsing,
        Map<String, Map<String, Integer>> perProof) {

    private static final Logger LOGGER = LoggerFactory.getLogger(RuleCoverageReport.class);

    /**
     * Merges per-proof fragments into an aggregate report.
     * <p>
     * The universe is the union of all fragment universes, keeping the first definition for a rule
     * key. Counts are summed globally and per proof id; {@code proofsUsing} counts each fragment
     * with a positive count of a rule once.
     *
     * @param fragments fragments to merge
     * @return the merged report
     */
    public static RuleCoverageReport merge(List<RuleCoverageFragment> fragments) {
        Map<String, RuleDefinition> universe = new TreeMap<>();
        Map<String, Integer> totalCounts = new TreeMap<>();
        Map<String, Integer> proofsUsing = new TreeMap<>();
        Map<String, Map<String, Integer>> perProof = new TreeMap<>();
        for (RuleCoverageFragment fragment : fragments) {
            fragment.universe().forEach(universe::putIfAbsent);
            Map<String, Integer> proofCounts =
                perProof.computeIfAbsent(fragment.proofId(), id -> new TreeMap<>());
            for (Map.Entry<String, Integer> count : fragment.counts().entrySet()) {
                int value = count.getValue();
                totalCounts.merge(count.getKey(), value, Integer::sum);
                proofCounts.merge(count.getKey(), value, Integer::sum);
                if (value > 0) {
                    proofsUsing.merge(count.getKey(), 1, Integer::sum);
                }
            }
        }
        // Rules applied outside the recorded profile universe (e.g. smt or other built-ins) must
        // still appear in reports; synthesize a minimal definition from their key.
        for (String key : totalCounts.keySet()) {
            universe.computeIfAbsent(key, RuleCoverageReport::definitionFromKey);
        }
        Map<String, Map<String, Integer>> immutablePerProof = new TreeMap<>();
        perProof.forEach(
            (id, counts) -> immutablePerProof.put(id, Collections.unmodifiableMap(counts)));
        return new RuleCoverageReport(Collections.unmodifiableMap(universe),
            Collections.unmodifiableMap(totalCounts), Collections.unmodifiableMap(proofsUsing),
            Collections.unmodifiableMap(immutablePerProof));
    }

    private static RuleDefinition definitionFromKey(String key) {
        if (key.startsWith("builtin:")) {
            return new RuleDefinition(key.substring("builtin:".length()), null, null, true);
        }
        return new RuleDefinition(key, null, null, false);
    }

    /**
     * Reads all JSON fragments below a fragment root directory.
     * <p>
     * Non-JSON files are ignored and unreadable fragments are logged and skipped. A missing or
     * non-directory root yields an empty list.
     *
     * @param fragmentRoot directory containing fragments
     * @return the readable fragments
     * @throws IOException if walking the directory fails
     */
    public static List<RuleCoverageFragment> readFragments(Path fragmentRoot)
            throws IOException {
        if (!Files.isDirectory(fragmentRoot)) {
            return List.of();
        }
        List<RuleCoverageFragment> fragments = new ArrayList<>();
        List<Path> files;
        try (Stream<Path> paths = Files.walk(fragmentRoot)) {
            files = paths.filter(Files::isRegularFile)
                    .filter(path -> path.toString().endsWith(".json"))
                    .sorted()
                    .toList();
        }
        for (Path file : files) {
            try {
                fragments.add(RuleCoverageJson.read(file));
            } catch (IOException | RuntimeException e) {
                LOGGER.warn("Skipping unreadable rule coverage fragment {}", file, e);
            }
        }
        return fragments;
    }

    /**
     * Returns all taclet rule keys in the universe that were never applied.
     *
     * @return sorted unused taclet rule keys
     */
    public List<String> unusedTaclets() {
        return unused(false);
    }

    /**
     * Returns all built-in rule keys in the universe that were never applied.
     *
     * @return sorted unused built-in rule keys
     */
    public List<String> unusedBuiltIns() {
        return unused(true);
    }

    private List<String> unused(boolean builtIn) {
        return universe.entrySet().stream()
                .filter(entry -> entry.getValue().builtIn() == builtIn)
                .filter(entry -> totalCounts.getOrDefault(entry.getKey(), 0) == 0)
                .map(Map.Entry::getKey)
                .sorted()
                .toList();
    }
}
