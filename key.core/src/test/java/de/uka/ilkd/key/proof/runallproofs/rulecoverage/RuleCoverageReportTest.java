/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;

/**
 * Verifies the merged rule-coverage report: union of rule universes, summed counts, proof usage
 * counts, per-proof data, unused rule lists, tolerant fragment reading from nested directories, and
 * the JSON and HTML report writers.
 */
class RuleCoverageReportTest {
    private static final String USED_TACLET = "t:used.key:1";
    private static final String UNUSED_TACLET = "t:unused.key:2";
    private static final String USED_BUILTIN = "builtin:oss";
    private static final String UNUSED_BUILTIN = "builtin:idle";

    private static Map<String, RuleDefinition> universe() {
        Map<String, RuleDefinition> universe = new LinkedHashMap<>();
        universe.put(USED_TACLET, new RuleDefinition("t", "used.key", 1, false));
        universe.put(UNUSED_TACLET, new RuleDefinition("t", "unused.key", 2, false));
        universe.put(USED_BUILTIN, new RuleDefinition("oss", null, null, true));
        universe.put(UNUSED_BUILTIN, new RuleDefinition("idle", null, null, true));
        return universe;
    }

    private static List<RuleCoverageFragment> fragments() {
        Map<String, Integer> p1Counts = new LinkedHashMap<>();
        p1Counts.put(USED_TACLET, 2);
        p1Counts.put(USED_BUILTIN, 1);
        Map<String, Integer> p2Counts = new LinkedHashMap<>();
        p2Counts.put(USED_TACLET, 3);
        return List.of(new RuleCoverageFragment("p1", p1Counts, universe()),
            new RuleCoverageFragment("p2", p2Counts, universe()));
    }

    @Test
    void mergeSumsCountsTracksProofsAndListsUnusedRules() {
        RuleCoverageReport report = RuleCoverageReport.merge(fragments());

        assertThat(report.universe()).containsOnlyKeys(USED_TACLET, UNUSED_TACLET, USED_BUILTIN,
            UNUSED_BUILTIN);
        assertThat(report.totalCounts()).containsEntry(USED_TACLET, 5)
                .containsEntry(USED_BUILTIN, 1);
        assertThat(report.proofsUsing()).containsEntry(USED_TACLET, 2)
                .containsEntry(USED_BUILTIN, 1);
        assertThat(report.perProof()).containsOnlyKeys("p1", "p2");
        assertThat(report.perProof().get("p1")).containsEntry(USED_TACLET, 2)
                .containsEntry(USED_BUILTIN, 1);
        assertThat(report.perProof().get("p2")).containsEntry(USED_TACLET, 3);
        assertThat(report.unusedTaclets()).containsExactly(UNUSED_TACLET);
        assertThat(report.unusedBuiltIns()).containsExactly(UNUSED_BUILTIN);
    }

    @Test
    void mergeSumsCountsForFragmentsWithSameProofId() {
        Map<String, Integer> first = Map.of(USED_TACLET, 2);
        Map<String, Integer> second = Map.of(USED_TACLET, 3);
        RuleCoverageReport report = RuleCoverageReport.merge(List.of(
            new RuleCoverageFragment("p1", first, universe()),
            new RuleCoverageFragment("p1", second, universe())));

        assertThat(report.totalCounts()).containsEntry(USED_TACLET, 5);
        assertThat(report.proofsUsing()).containsEntry(USED_TACLET, 2);
        assertThat(report.perProof().get("p1")).containsEntry(USED_TACLET, 5);
    }

    @Test
    void readFragmentsReadsOnlyJsonFromNestedRoot(@TempDir Path tempDir) throws Exception {
        Path nested = tempDir.resolve("task").resolve("nested");
        Files.createDirectories(nested);
        List<RuleCoverageFragment> fragments = fragments();
        RuleCoverageJson.write(nested.resolve("a.json"), fragments.get(0));
        RuleCoverageJson.write(tempDir.resolve("b.json"), fragments.get(1));
        Files.writeString(nested.resolve("notes.txt"), "not json");

        List<RuleCoverageFragment> read = RuleCoverageReport.readFragments(tempDir);

        assertThat(read).extracting(RuleCoverageFragment::proofId)
                .containsExactlyInAnyOrder("p1", "p2");
    }

    @Test
    void readFragmentsSkipsMalformedJson(@TempDir Path tempDir) throws Exception {
        RuleCoverageJson.write(tempDir.resolve("valid.json"), fragments().get(0));
        Files.writeString(tempDir.resolve("broken.json"), "{not json");

        List<RuleCoverageFragment> read = RuleCoverageReport.readFragments(tempDir);

        assertThat(read).extracting(RuleCoverageFragment::proofId).containsExactly("p1");
    }

    @Test
    void emptyOrMissingRootsYieldEmptyReport(@TempDir Path tempDir) throws Exception {
        Path empty = tempDir.resolve("empty");
        Files.createDirectories(empty);
        Path missing = tempDir.resolve("missing");

        assertThat(RuleCoverageReport.readFragments(empty)).isEmpty();
        assertThat(RuleCoverageReport.readFragments(missing)).isEmpty();

        RuleCoverageReport report = RuleCoverageReport.merge(List.of());
        assertThat(report.universe()).isEmpty();
        assertThat(report.totalCounts()).isEmpty();
        assertThat(report.proofsUsing()).isEmpty();
        assertThat(report.perProof()).isEmpty();
        assertThat(report.unusedTaclets()).isEmpty();
        assertThat(report.unusedBuiltIns()).isEmpty();
    }

    @Test
    void writeJsonProducesParseableReport(@TempDir Path tempDir) throws Exception {
        RuleCoverageReport report = RuleCoverageReport.merge(fragments());
        Path out = tempDir.resolve("rule-coverage.json");

        RuleCoverageWriters.writeJson(report, out);

        JsonNode root = new ObjectMapper().readTree(out.toFile());
        assertThat(root.path("universe").has(UNUSED_TACLET)).isTrue();
        assertThat(root.path("totalCounts").path(USED_TACLET).asInt()).isEqualTo(5);
        assertThat(root.path("proofsUsing").path(USED_TACLET).asInt()).isEqualTo(2);
        assertThat(root.path("perProof").has("p1")).isTrue();
        assertThat(root.path("perProof").path("p2").path(USED_TACLET).asInt()).isEqualTo(3);
    }

    @Test
    void writeHtmlListsSummaryUnusedRulesAndPerProofCounts(@TempDir Path tempDir)
            throws Exception {
        RuleCoverageReport report = RuleCoverageReport.merge(fragments());
        Path out = tempDir.resolve("rule-coverage.html");

        RuleCoverageWriters.writeHtml(report, out);

        String html = Files.readString(out);
        assertThat(html).contains(UNUSED_TACLET, UNUSED_BUILTIN);
        assertThat(html).contains(USED_TACLET, USED_BUILTIN);
        assertThat(html).contains("p1", "p2");
        assertThat(html)
                .contains("<td>" + USED_TACLET + "</td><td>5</td><td>2</td><td>taclet</td>");
        assertThat(html).contains("<tr><th>Used taclets</th><td>1</td><td>50.0%</td></tr>");
        assertThat(html).contains("<tr><th>Used built-ins</th><td>1</td><td>50.0%</td></tr>");
    }

    @Test
    void writeHtmlEscapesSpecialCharacters(@TempDir Path tempDir) throws Exception {
        String key = "bad<script>key";
        RuleCoverageReport report = RuleCoverageReport.merge(List.of(new RuleCoverageFragment(
            "proof<1>", Map.of(key, 1),
            Map.of(key, new RuleDefinition("bad", null, null, false)))));

        Path out = tempDir.resolve("escaped.html");
        RuleCoverageWriters.writeHtml(report, out);

        String html = Files.readString(out);
        assertThat(html).doesNotContain("<script>").doesNotContain("proof<1>");
        assertThat(html).contains("bad&lt;script&gt;key").contains("proof&lt;1&gt;");
    }

    @Test
    void mergeSynthesizesDefinitionsForCountedKeysOutsideUniverse(@TempDir Path tempDir)
            throws Exception {
        String externalBuiltin = "builtin:SMTRule";
        String externalTaclet = "externalRule";
        Map<String, Integer> counts = new LinkedHashMap<>();
        counts.put(USED_TACLET, 1);
        counts.put(USED_BUILTIN, 1);
        counts.put(externalBuiltin, 2);
        counts.put(externalTaclet, 1);

        RuleCoverageReport report = RuleCoverageReport.merge(
            List.of(new RuleCoverageFragment("p1", counts, universe())));

        assertThat(report.universe()).containsKey(externalBuiltin).containsKey(externalTaclet);
        assertThat(report.universe().get(externalBuiltin))
                .isEqualTo(new RuleDefinition("SMTRule", null, null, true));
        assertThat(report.universe().get(externalTaclet))
                .isEqualTo(new RuleDefinition("externalRule", null, null, false));
        assertThat(report.totalCounts()).containsEntry(externalBuiltin, 2)
                .containsEntry(externalTaclet, 1);
        assertThat(report.unusedTaclets()).containsExactly(UNUSED_TACLET);
        assertThat(report.unusedBuiltIns()).containsExactly(UNUSED_BUILTIN);

        Path html = tempDir.resolve("report.html");
        RuleCoverageWriters.writeHtml(report, html);
        assertThat(Files.readString(html)).contains(externalBuiltin, externalTaclet);

        Path xml = tempDir.resolve("report.xml");
        RuleCoverageXmlWriter.write(report, xml);
        String xmlText = Files.readString(xml);
        assertThat(xmlText).contains("name=\"SMTRule\"", "name=\"externalRule\"",
            "name=\"de/uka/ilkd/key/builtin/builtinRules\"",
            "name=\"de/uka/ilkd/key/rules/generated\"");
    }

    @Test
    void mergeReturnsUnmodifiableMaps() {
        RuleCoverageReport report = RuleCoverageReport.merge(fragments());

        assertThatThrownBy(() -> report.universe().clear())
                .isInstanceOf(UnsupportedOperationException.class);
        assertThatThrownBy(() -> report.totalCounts().clear())
                .isInstanceOf(UnsupportedOperationException.class);
        assertThatThrownBy(() -> report.proofsUsing().clear())
                .isInstanceOf(UnsupportedOperationException.class);
        assertThatThrownBy(() -> report.perProof().clear())
                .isInstanceOf(UnsupportedOperationException.class);
        assertThatThrownBy(() -> report.perProof().get("p1").clear())
                .isInstanceOf(UnsupportedOperationException.class);
    }
}
