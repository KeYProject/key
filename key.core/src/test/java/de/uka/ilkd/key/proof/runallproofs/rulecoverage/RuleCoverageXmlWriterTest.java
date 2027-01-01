/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.StringReader;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import javax.xml.parsers.DocumentBuilderFactory;

import org.jspecify.annotations.NullMarked;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.w3c.dom.Document;
import org.w3c.dom.Element;
import org.w3c.dom.Node;
import org.w3c.dom.NodeList;
import org.xml.sax.InputSource;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Verifies the JaCoCo-schema XML writer for merged rule-coverage reports: mapping of parsed,
 * generated and built-in rules to packages, classes and methods, method/sourcefile/roll-up
 * counters, and XML escaping.
 */
@NullMarked
class RuleCoverageXmlWriterTest {
    private static final String COVERED_TACLET = "coveredRule:used.key:10";
    private static final String UNUSED_TACLET = "unusedRule:used.key:20";
    private static final String GENERATED_TACLET = "generatedRule";
    private static final String USED_BUILTIN = "builtin:oss";
    private static final String UNUSED_BUILTIN = "builtin:unused";

    private static RuleCoverageReport report() {
        Map<String, RuleDefinition> universe = new LinkedHashMap<>();
        universe.put(COVERED_TACLET, new RuleDefinition("coveredRule", "used.key", 10, false));
        universe.put(UNUSED_TACLET, new RuleDefinition("unusedRule", "used.key", 20, false));
        universe.put(GENERATED_TACLET, new RuleDefinition("generatedRule", null, null, false));
        universe.put(USED_BUILTIN, new RuleDefinition("oss", null, null, true));
        universe.put(UNUSED_BUILTIN, new RuleDefinition("unused", null, null, true));

        Map<String, Integer> counts = new LinkedHashMap<>();
        counts.put(COVERED_TACLET, 2);
        counts.put(GENERATED_TACLET, 1);
        counts.put(USED_BUILTIN, 1);
        return RuleCoverageReport.merge(
            List.of(new RuleCoverageFragment("proof1", counts, universe)));
    }

    private static Document parse(Path file) throws Exception {
        DocumentBuilderFactory factory = DocumentBuilderFactory.newInstance();
        factory.setValidating(false);
        factory.setFeature("http://apache.org/xml/features/nonvalidating/load-external-dtd",
            false);
        factory.setFeature("http://xml.org/sax/features/external-general-entities", false);
        factory.setFeature("http://xml.org/sax/features/external-parameter-entities", false);
        var builder = factory.newDocumentBuilder();
        builder.setEntityResolver(
            (publicId, systemId) -> new InputSource(new StringReader("")));
        return builder.parse(file.toFile());
    }

    private static List<Element> children(Element parent, String tag) {
        List<Element> result = new ArrayList<>();
        NodeList nodes = parent.getElementsByTagName(tag);
        for (int i = 0; i < nodes.getLength(); i++) {
            Node node = nodes.item(i);
            if (node.getParentNode() == parent) {
                result.add((Element) node);
            }
        }
        return result;
    }

    private static Element child(Element parent, String tag) {
        List<Element> matches = children(parent, tag);
        assertThat(matches).as("single <%s> child", tag).hasSize(1);
        return matches.get(0);
    }

    private static Element findNamed(Element parent, String tag, String attribute, String value) {
        return children(parent, tag).stream()
                .filter(element -> value.equals(element.getAttribute(attribute)))
                .findFirst()
                .orElseThrow(() -> new AssertionError(
                    "No <" + tag + "> with " + attribute + "=" + value));
    }

    private static Element counter(Element parent, String type) {
        List<Element> matches = children(parent, "counter").stream()
                .filter(element -> type.equals(element.getAttribute("type")))
                .toList();
        assertThat(matches).as("counter of type %s", type).hasSize(1);
        return matches.get(0);
    }

    private static void assertCounter(Element parent, String type, int missed, int covered) {
        Element counter = counter(parent, type);
        assertThat(counter.getAttribute("missed")).as("%s missed", type)
                .isEqualTo(String.valueOf(missed));
        assertThat(counter.getAttribute("covered")).as("%s covered", type)
                .isEqualTo(String.valueOf(covered));
    }

    @Test
    void writesJacocoSchemaWithParsedGeneratedAndBuiltInRules(@TempDir Path tempDir)
            throws Exception {
        Path out = tempDir.resolve("rule-coverage.xml");

        RuleCoverageXmlWriter.write(report(), out);

        Document document = parse(out);
        Element report = document.getDocumentElement();
        assertThat(report.getTagName()).isEqualTo("report");
        assertThat(report.getAttribute("name")).isEqualTo("rule-coverage");

        Element rulesPackage = findNamed(report, "package", "name", "de/uka/ilkd/key/rules");
        Element usedClass = findNamed(rulesPackage, "class", "sourcefilename", "used.key");
        assertThat(usedClass.getAttribute("name")).isEqualTo("de/uka/ilkd/key/rules/used_key");

        Element covered = findNamed(usedClass, "method", "name", "coveredRule");
        assertThat(covered.getAttribute("desc")).isEqualTo("()V");
        assertThat(covered.getAttribute("line")).isEqualTo("10");
        assertCounter(covered, "INSTRUCTION", 0, 1);
        assertCounter(covered, "LINE", 0, 1);
        assertCounter(covered, "METHOD", 0, 1);

        Element unused = findNamed(usedClass, "method", "name", "unusedRule");
        assertThat(unused.getAttribute("desc")).isEqualTo("()V");
        assertThat(unused.getAttribute("line")).isEqualTo("20");
        assertCounter(unused, "INSTRUCTION", 1, 0);
        assertCounter(unused, "LINE", 1, 0);
        assertCounter(unused, "METHOD", 1, 0);

        Element sourcefile = findNamed(rulesPackage, "sourcefile", "name", "used.key");
        List<Element> lines = children(sourcefile, "line");
        assertThat(lines).hasSize(2);
        assertThat(lines.get(0).getAttribute("nr")).isEqualTo("10");
        assertThat(lines.get(0).getAttribute("mi")).isEqualTo("0");
        assertThat(lines.get(0).getAttribute("ci")).isEqualTo("1");
        assertThat(lines.get(0).getAttribute("mb")).isEqualTo("0");
        assertThat(lines.get(0).getAttribute("cb")).isEqualTo("0");
        assertThat(lines.get(1).getAttribute("nr")).isEqualTo("20");
        assertThat(lines.get(1).getAttribute("mi")).isEqualTo("1");
        assertThat(lines.get(1).getAttribute("ci")).isEqualTo("0");
        assertCounter(sourcefile, "INSTRUCTION", 1, 1);
        assertCounter(sourcefile, "LINE", 1, 1);
        assertCounter(sourcefile, "METHOD", 1, 1);

        Element generatedClass = findNamed(rulesPackage, "class", "name",
            "de/uka/ilkd/key/rules/generated");
        assertThat(generatedClass.hasAttribute("sourcefilename")).isFalse();
        Element generated = findNamed(generatedClass, "method", "name", "generatedRule");
        assertThat(generated.getAttribute("desc")).isEqualTo("()V");
        assertThat(generated.hasAttribute("line")).isFalse();
        assertCounter(generated, "INSTRUCTION", 0, 1);
        assertCounter(generated, "METHOD", 0, 1);
        assertThat(children(generated, "counter")).noneMatch(
            element -> "LINE".equals(element.getAttribute("type")));

        Element builtinPackage = findNamed(report, "package", "name",
            "de/uka/ilkd/key/builtin");
        Element builtinClass = findNamed(builtinPackage, "class", "name",
            "de/uka/ilkd/key/builtin/builtinRules");
        assertThat(builtinClass.hasAttribute("sourcefilename")).isFalse();
        Element usedBuiltin = findNamed(builtinClass, "method", "name", "oss");
        assertThat(usedBuiltin.hasAttribute("line")).isFalse();
        assertCounter(usedBuiltin, "INSTRUCTION", 0, 1);
        assertCounter(usedBuiltin, "METHOD", 0, 1);
        Element unusedBuiltin = findNamed(builtinClass, "method", "name", "unused");
        assertThat(unusedBuiltin.hasAttribute("line")).isFalse();
        assertCounter(unusedBuiltin, "INSTRUCTION", 1, 0);
        assertCounter(unusedBuiltin, "METHOD", 1, 0);

        assertCounter(usedClass, "INSTRUCTION", 1, 1);
        assertCounter(usedClass, "LINE", 1, 1);
        assertCounter(usedClass, "METHOD", 1, 1);
        assertCounter(generatedClass, "INSTRUCTION", 0, 1);
        assertCounter(generatedClass, "METHOD", 0, 1);
        assertCounter(rulesPackage, "INSTRUCTION", 1, 2);
        assertCounter(rulesPackage, "LINE", 1, 1);
        assertCounter(rulesPackage, "METHOD", 1, 2);
        assertCounter(builtinPackage, "INSTRUCTION", 1, 1);
        assertCounter(builtinPackage, "METHOD", 1, 1);
        assertCounter(report, "INSTRUCTION", 2, 3);
        assertCounter(report, "LINE", 1, 1);
        assertCounter(report, "METHOD", 2, 3);
    }

    @Test
    void escapesXmlAttributeValues(@TempDir Path tempDir) throws Exception {
        String ruleName = "bad<rule>&\"'";
        String fileName = "a&b<c.key";
        String key = ruleName + ":" + fileName + ":7";
        Map<String, RuleDefinition> universe =
            Map.of(key, new RuleDefinition(ruleName, fileName, 7, false));
        RuleCoverageReport report = RuleCoverageReport.merge(List.of(
            new RuleCoverageFragment("proof", Map.of(key, 1), universe)));
        Path out = tempDir.resolve("escaped.xml");

        RuleCoverageXmlWriter.write(report, out);

        Document document = parse(out);
        Element rulesPackage =
            findNamed(document.getDocumentElement(), "package", "name", "de/uka/ilkd/key/rules");
        Element clazz = findNamed(rulesPackage, "class", "sourcefilename", fileName);
        Element method = findNamed(clazz, "method", "name", ruleName);
        assertCounter(method, "INSTRUCTION", 0, 1);
    }
}
