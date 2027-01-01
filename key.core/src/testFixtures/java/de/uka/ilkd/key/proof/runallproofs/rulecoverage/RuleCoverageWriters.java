/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Locale;
import java.util.Map;

import com.fasterxml.jackson.databind.ObjectMapper;
import org.jspecify.annotations.NullMarked;

/** Writes aggregate rule-coverage reports as JSON and HTML. */
@NullMarked
public final class RuleCoverageWriters {
    private static final ObjectMapper MAPPER = new ObjectMapper();

    private RuleCoverageWriters() {
    }

    /**
     * Writes an aggregate report as pretty-printed JSON.
     *
     * @param report report to write
     * @param path target file
     * @throws IOException if writing fails
     */
    public static void writeJson(RuleCoverageReport report, Path path) throws IOException {
        createParentDirectories(path);
        MAPPER.writerWithDefaultPrettyPrinter().writeValue(path.toFile(), report);
    }

    /**
     * Writes an aggregate report as an HTML page with summary, unused rules and per-proof sections.
     *
     * @param report report to write
     * @param path target file
     * @throws IOException if writing fails
     */
    public static void writeHtml(RuleCoverageReport report, Path path) throws IOException {
        createParentDirectories(path);
        StringBuilder html = new StringBuilder();
        html.append("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n")
                .append("<meta charset=\"UTF-8\">\n")
                .append("<title>Rule Coverage Report</title>\n")
                .append("<style>")
                .append("body{font-family:sans-serif;margin:2rem;}")
                .append("table{border-collapse:collapse;margin-bottom:2rem;}")
                .append("th,td{border:1px solid #ccc;padding:0.25rem 0.5rem;text-align:left;}")
                .append("</style>\n</head>\n<body>\n")
                .append("<h1>Rule Coverage Report</h1>\n");

        long definedTaclets = report.universe().values().stream()
                .filter(definition -> !definition.builtIn()).count();
        long definedBuiltIns = report.universe().size() - definedTaclets;
        long usedTaclets = report.universe().entrySet().stream()
                .filter(entry -> !entry.getValue().builtIn())
                .filter(entry -> report.totalCounts().getOrDefault(entry.getKey(), 0) > 0)
                .count();
        long usedBuiltIns = report.universe().entrySet().stream()
                .filter(entry -> entry.getValue().builtIn())
                .filter(entry -> report.totalCounts().getOrDefault(entry.getKey(), 0) > 0)
                .count();
        long unusedTaclets = report.unusedTaclets().size();
        long unusedBuiltIns = report.unusedBuiltIns().size();

        html.append("<section id=\"summary\">\n<h2>Summary</h2>\n<table>\n")
                .append("<tr><th>Metric</th><th>Count</th><th>Percentage</th></tr>\n")
                .append(row("Proofs", String.valueOf(report.perProof().size()), "-"))
                .append(row("Defined taclets", String.valueOf(definedTaclets),
                    percentage(definedTaclets, definedTaclets)))
                .append(row("Used taclets", String.valueOf(usedTaclets),
                    percentage(usedTaclets, definedTaclets)))
                .append(row("Unused taclets", String.valueOf(unusedTaclets),
                    percentage(unusedTaclets, definedTaclets)))
                .append(row("Defined built-ins", String.valueOf(definedBuiltIns),
                    percentage(definedBuiltIns, definedBuiltIns)))
                .append(row("Used built-ins", String.valueOf(usedBuiltIns),
                    percentage(usedBuiltIns, definedBuiltIns)))
                .append(row("Unused built-ins", String.valueOf(unusedBuiltIns),
                    percentage(unusedBuiltIns, definedBuiltIns)))
                .append("</table>\n</section>\n");

        appendUnusedSection(html, "unused-taclets", "Unused Taclets", report.unusedTaclets());
        appendUnusedSection(html, "unused-builtins", "Unused Built-ins",
            report.unusedBuiltIns());

        html.append("<section id=\"rules\">\n<h2>All Rules</h2>\n<table>\n")
                .append("<tr><th>Rule</th><th>Total count</th><th>Proofs using</th>")
                .append("<th>Kind</th></tr>\n");
        for (Map.Entry<String, RuleDefinition> entry : report.universe().entrySet()) {
            String key = entry.getKey();
            html.append("<tr><td>").append(escape(key)).append("</td><td>")
                    .append(report.totalCounts().getOrDefault(key, 0)).append("</td><td>")
                    .append(report.proofsUsing().getOrDefault(key, 0)).append("</td><td>")
                    .append(entry.getValue().builtIn() ? "built-in" : "taclet")
                    .append("</td></tr>\n");
        }
        html.append("</table>\n</section>\n");

        html.append("<section id=\"per-proof\">\n<h2>Per-Proof Coverage</h2>\n");
        for (Map.Entry<String, Map<String, Integer>> proof : report.perProof().entrySet()) {
            html.append("<h3>").append(escape(proof.getKey())).append("</h3>\n<table>\n")
                    .append("<tr><th>Rule</th><th>Count</th></tr>\n");
            for (Map.Entry<String, Integer> count : proof.getValue().entrySet()) {
                html.append("<tr><td>").append(escape(count.getKey())).append("</td><td>")
                        .append(count.getValue()).append("</td></tr>\n");
            }
            html.append("</table>\n");
        }
        html.append("</section>\n</body>\n</html>\n");

        Files.writeString(path, html.toString(), StandardCharsets.UTF_8);
    }

    private static void appendUnusedSection(StringBuilder html, String id, String title,
            List<String> keys) {
        html.append("<section id=\"").append(id).append("\">\n<h2>").append(title)
                .append(" (").append(keys.size()).append(")</h2>\n");
        if (keys.isEmpty()) {
            html.append("<p>None.</p>\n");
        } else {
            html.append("<table>\n<tr><th>Rule</th></tr>\n");
            for (String key : keys) {
                html.append("<tr><td>").append(escape(key)).append("</td></tr>\n");
            }
            html.append("</table>\n");
        }
        html.append("</section>\n");
    }

    private static String row(String label, String value, String percentage) {
        return "<tr><th>" + escape(label) + "</th><td>" + escape(value) + "</td><td>"
            + escape(percentage) + "</td></tr>\n";
    }

    private static String percentage(long part, long total) {
        if (total == 0) {
            return "0.0%";
        }
        return String.format(Locale.ROOT, "%.1f%%", 100.0 * part / total);
    }

    private static String escape(String value) {
        return value.replace("&", "&amp;")
                .replace("<", "&lt;")
                .replace(">", "&gt;")
                .replace("\"", "&quot;")
                .replace("'", "&#39;");
    }

    private static void createParentDirectories(Path path) throws IOException {
        Path parent = path.getParent();
        if (parent != null) {
            Files.createDirectories(parent);
        }
    }
}
