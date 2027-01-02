/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;

/**
 * Compares one RunAllProofs suite's statistics with the committed baseline and reports
 * regressions.
 *
 * <p>
 * The per-module JUnit gate tests reach this through
 * {@link ProofStatisticsGateAssertions}; the baseline updater uses the same evaluation
 * model when it refreshes the reference.
 */
public final class ProofStatisticsGate {
    /** A single value that exceeded its allowed growth. */
    public record Regression(String suite, String name, String metric, long baseline,
            long current) {
    }

    /** The outcome of one suite comparison. */
    public record Result(String suite, List<Regression> regressions, List<String> missing,
            List<String> added, List<String> errors, int baselineProofs, long baselineNodes,
            long currentNode, long baselineRuleApps, long currentRuleApps,
            long baselineBranches, long currentBranches,
            List<ProofStatistics> currentProofs, GateTolerance tolerance) {

        /** @return whether the gate must fail */
        public boolean failed() {
            return !errors.isEmpty() || !regressions.isEmpty() || !missing.isEmpty();
        }

        /**
         * @param failOnAdded whether proofs missing from the baseline are a failure
         * @return whether the gate must fail under that policy
         */
        public boolean failed(boolean failOnAdded) {
            return failed() || (failOnAdded && !added.isEmpty());
        }

        /** @return a Markdown report suitable for a CI step summary */
        public String toMarkdown() {
            return toMarkdown(false);
        }

        /**
         * @param failOnAdded whether proofs missing from the baseline are reported as a failure
         * @return a Markdown report suitable for a CI step summary
         */
        public String toMarkdown(boolean failOnAdded) {
            StringBuilder markdown = new StringBuilder();
            markdown.append("### Proof statistics gate — ").append(suite).append("\n\n");
            markdown.append(failed(failOnAdded) ? "**FAIL**" : "**PASS**").append("\n\n");
            markdown.append(String.format(Locale.ROOT,
                "Baseline: %d proofs, %d nodes, %d rule apps%n", baselineProofs,
                baselineNodes, baselineRuleApps));
            markdown.append(String.format(Locale.ROOT,
                "Current:  %d proofs, %d nodes, %d rule apps%n", currentProofs.size(),
                currentNode, currentRuleApps));
            markdown.append(String.format(Locale.ROOT,
                "Tolerance: %+.1f%% or %d per proof, %+.1f%% for the suite total%n%n",
                tolerance.perProofRelative() * 100, tolerance.perProofAbsolute(),
                tolerance.totalRelative() * 100));

            if (!errors.isEmpty()) {
                markdown.append("**Errors**\n\n");
                for (String error : errors) {
                    markdown.append("- ").append(error).append('\n');
                }
                markdown.append('\n');
            }
            if (!regressions.isEmpty()) {
                markdown.append("| Proof | Metric | Baseline | Current | Delta |\n");
                markdown.append("|---|---|---:|---:|---:|\n");
                for (Regression regression : regressions) {
                    double delta = regression.baseline() == 0 ? 0
                            : 100.0 * (regression.current() - regression.baseline())
                                    / regression.baseline();
                    markdown.append(String.format(Locale.ROOT,
                        "| `%s` | %s | %d | %d | %+.1f%% |%n", regression.name(),
                        regression.metric(), regression.baseline(), regression.current(),
                        delta));
                }
                markdown.append('\n');
            }
            if (!missing.isEmpty()) {
                markdown.append("**Missing proofs** (present in the baseline, absent now)\n\n");
                for (String name : missing) {
                    markdown.append("- `").append(name).append("`\n");
                }
                markdown.append('\n');
            }
            if (!added.isEmpty()) {
                markdown.append("<details><summary>New proofs (").append(added.size())
                        .append("), not gated until the next baseline update</summary>\n\n");
                for (String name : added) {
                    markdown.append("- `").append(name).append("`\n");
                }
                markdown.append("\n</details>\n\n");
            }

            long automode = currentProofs.stream()
                    .mapToLong(ProofStatistics::automodeTimeMillis).sum();
            long overall =
                currentProofs.stream().mapToLong(ProofStatistics::overallTimeMillis).sum();
            long memory = currentProofs.stream().mapToLong(ProofStatistics::memoryKb).sum();
            markdown.append(String.format(Locale.ROOT,
                "Advisory (not gated): branches baseline %d, current %d%n", baselineBranches,
                currentBranches));
            markdown.append(String.format(Locale.ROOT,
                "Advisory (current run only): automode %d ms, overall %d ms, memory %d kB%n",
                automode, overall, memory));
            return markdown.toString();
        }
    }

    private ProofStatisticsGate() {
    }

    /**
     * Compares the current rows of one suite with the baseline.
     *
     * @param suite the suite name
     * @param current the current rows
     * @param baseline the committed baseline
     * @param tolerance the allowed growth
     * @return the comparison result
     */
    public static Result evaluate(String suite, List<ProofStatistics> current,
            ProofStatisticsBaseline baseline, GateTolerance tolerance) {
        Map<String, ProofStatistics> byKey = StatisticsKey.index(current);
        List<Regression> regressions = new ArrayList<>();
        List<String> missing = new ArrayList<>();
        List<String> added = new ArrayList<>();
        List<String> errors = new ArrayList<>();

        if (byKey.isEmpty()) {
            errors.add("no statistics found for suite " + suite);
        }
        List<ProofStatisticsBaseline.Entry> baselineEntries = baseline.entries(suite);
        if (baselineEntries.isEmpty()) {
            errors.add("no baseline entries for suite " + suite
                + "; run the module's updateProofStatisticsBaseline task to create them");
        }

        long baselineNodes = 0;
        long currentNode = 0;
        long baselineRuleApps = 0;
        long currentRuleApps = 0;
        long baselineBranches = 0;
        long currentBranches = 0;
        Set<String> baselineNames = new HashSet<>();
        for (ProofStatisticsBaseline.Entry entry : baselineEntries) {
            baselineNames.add(entry.name());
            ProofStatistics proof = byKey.get(entry.name());
            if (proof == null) {
                missing.add(entry.name());
                continue;
            }
            baselineNodes += entry.nodes();
            currentNode += proof.nodes();
            baselineRuleApps += entry.ruleApps();
            currentRuleApps += proof.totalRuleApps();
            baselineBranches += entry.branches();
            currentBranches += proof.branches();

            if (tolerance.exceedsPerProof(entry.nodes(), proof.nodes())) {
                regressions.add(
                    new Regression(suite, entry.name(), "Nodes", entry.nodes(), proof.nodes()));
            }
            if (tolerance.exceedsPerProof(entry.ruleApps(), proof.totalRuleApps())) {
                regressions.add(new Regression(suite, entry.name(), "Rule apps", entry.ruleApps(),
                    proof.totalRuleApps()));
            }
            if (entry.closed() && !proof.closed()) {
                regressions.add(new Regression(suite, entry.name(), "Closed", 1, 0));
            }
        }
        for (String name : byKey.keySet()) {
            if (!baselineNames.contains(name)) {
                added.add(name);
            }
        }
        if (!baselineEntries.isEmpty()) {
            if (tolerance.exceedsTotal(baselineNodes, currentNode)) {
                regressions.add(new Regression(suite, "<suite total>", "Nodes (total)",
                    baselineNodes, currentNode));
            }
            if (tolerance.exceedsTotal(baselineRuleApps, currentRuleApps)) {
                regressions.add(new Regression(suite, "<suite total>", "Rule apps (total)",
                    baselineRuleApps, currentRuleApps));
            }
        }

        return new Result(suite, List.copyOf(regressions), List.copyOf(missing),
            List.copyOf(added), List.copyOf(errors), baselineEntries.size(), baselineNodes,
            currentNode, baselineRuleApps, currentRuleApps, baselineBranches, currentBranches,
            List.copyOf(byKey.values()), tolerance);
    }
}
