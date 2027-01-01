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
import static org.assertj.core.api.Assertions.assertThatCode;

/**
 * Verifies the rule-coverage report CLI entry point: merges fragments from multiple root
 * directories, writes the JSON, HTML, and XML reports into the output directory, and reports bad
 * arguments cleanly.
 */
class RuleCoverageReportMainTest {
    private static RuleCoverageFragment fragment(String proofId, String ruleKey, String ruleName) {
        Map<String, RuleDefinition> universe = new LinkedHashMap<>();
        universe.put(ruleKey, new RuleDefinition(ruleName, "rules.key", 7, false));
        return new RuleCoverageFragment(proofId, Map.of(ruleKey, 1), universe);
    }

    @Test
    void runMergesFragmentsFromAllRootsAndWritesAllReports(@TempDir Path tempDir)
            throws Exception {
        Path rootA = tempDir.resolve("rootA");
        Path rootB = tempDir.resolve("rootB");
        Path outDir = tempDir.resolve("out");
        Files.createDirectories(rootA);
        Files.createDirectories(rootB);
        RuleCoverageJson.write(rootA.resolve("a.json"),
            fragment("task:proofA", "ruleA:rules.key:7", "ruleA"));
        RuleCoverageJson.write(rootB.resolve("b.json"),
            fragment("task:proofB", "ruleB:rules.key:7", "ruleB"));

        RuleCoverageReportMain.run(outDir, List.of(rootA, rootB));

        Path json = outDir.resolve("rule-coverage.json");
        Path html = outDir.resolve("rule-coverage.html");
        Path xml = outDir.resolve("rule-coverage.xml");
        assertThat(json).exists();
        assertThat(html).exists();
        assertThat(xml).exists();

        JsonNode root = new ObjectMapper().readTree(json.toFile());
        assertThat(root.path("perProof").has("task:proofB")).isTrue();
        assertThat(root.path("perProof").has("task:proofA")).isTrue();
        assertThat(root.path("totalCounts").path("ruleA:rules.key:7").asInt()).isEqualTo(1);
        assertThat(root.path("totalCounts").path("ruleB:rules.key:7").asInt()).isEqualTo(1);
        String htmlText = Files.readString(html);
        assertThat(htmlText).contains("task:proofB", "task:proofA", "ruleA", "ruleB");
        String xmlText = Files.readString(xml);
        assertThat(xmlText).contains("<report name=\"rule-coverage\">")
                .contains("<package name=\"de/uka/ilkd/key/rules\">")
                .contains("<class name=\"de/uka/ilkd/key/rules/rules_key\""
                    + " sourcefilename=\"rules.key\">")
                .contains("<method name=\"ruleA\" desc=\"()V\" line=\"7\">")
                .contains("<method name=\"ruleB\" desc=\"()V\" line=\"7\">");
    }

    @Test
    void badArgumentsPrintUsageAndDoNotThrow() {
        assertThat(RuleCoverageReportMain.usage()).contains("<outputDir>", "<fragmentDir>");
        assertThatCode(() -> RuleCoverageReportMain.main(new String[0]))
                .doesNotThrowAnyException();
        assertThatCode(() -> RuleCoverageReportMain.main(new String[] { "onlyOut" }))
                .doesNotThrowAnyException();
    }
}
