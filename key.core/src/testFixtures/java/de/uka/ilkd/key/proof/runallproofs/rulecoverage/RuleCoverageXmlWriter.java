/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Writes an aggregate rule-coverage report in the JaCoCo XML report schema.
 * <p>
 * Parsed taclets are grouped by source file into classes of the {@code de/uka/ilkd/key/rules}
 * package, generated taclets form the class {@code generated} of that package, and built-in rules
 * form the class {@code builtinRules} of the {@code de/uka/ilkd/key/builtin} package. Package and
 * class names use JVM (slash) notation as required by the JaCoCo report DTD.
 */
@NullMarked
public final class RuleCoverageXmlWriter {
    private static final String RULES_PACKAGE = "de/uka/ilkd/key/rules";
    private static final String BUILTIN_PACKAGE = "de/uka/ilkd/key/builtin";
    private static final String GENERATED_CLASS = "generated";
    private static final String BUILTIN_CLASS = "builtinRules";

    private static final Comparator<MethodEntry> METHOD_ORDER =
        Comparator.comparing((MethodEntry method) -> method.line == null ? Integer.MAX_VALUE
                : method.line)
                .thenComparing(method -> method.name);

    private RuleCoverageXmlWriter() {
    }

    /**
     * Writes the report as a JaCoCo-schema XML file.
     *
     * @param report report to write
     * @param out target file
     * @throws IOException if writing fails
     */
    public static void write(RuleCoverageReport report, Path out) throws IOException {
        Map<String, ClassEntry> ruleClasses = new TreeMap<>();
        List<MethodEntry> generatedMethods = new ArrayList<>();
        List<MethodEntry> builtinMethods = new ArrayList<>();

        for (Map.Entry<String, RuleDefinition> entry : new TreeMap<>(report.universe())
                .entrySet()) {
            RuleDefinition definition = entry.getValue();
            boolean covered = report.totalCounts().getOrDefault(entry.getKey(), 0) > 0;
            MethodEntry method = new MethodEntry(definition.name(), definition.line(), covered);
            if (definition.builtIn()) {
                builtinMethods.add(method);
            } else if (definition.file() != null) {
                String fileName = definition.file();
                String className = sanitizeFileName(fileName);
                ruleClasses.computeIfAbsent(className,
                    name -> new ClassEntry(RULES_PACKAGE + "/" + name, fileName)).methods
                        .add(method);
            } else {
                generatedMethods.add(method);
            }
        }
        if (!generatedMethods.isEmpty()) {
            ruleClasses.computeIfAbsent(GENERATED_CLASS,
                name -> new ClassEntry(RULES_PACKAGE + "/" + name, null)).methods
                    .addAll(generatedMethods);
        }

        Map<String, List<ClassEntry>> packages = new TreeMap<>();
        if (!ruleClasses.isEmpty()) {
            packages.put(RULES_PACKAGE, new ArrayList<>(ruleClasses.values()));
        }
        if (!builtinMethods.isEmpty()) {
            ClassEntry builtinClass = new ClassEntry(BUILTIN_PACKAGE + "/" + BUILTIN_CLASS, null);
            builtinClass.methods.addAll(builtinMethods);
            packages.put(BUILTIN_PACKAGE, List.of(builtinClass));
        }

        StringBuilder xml = new StringBuilder();
        xml.append("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n")
                .append("<!DOCTYPE report PUBLIC \"-//JACOCO//DTD Report 1.1//EN\"")
                .append(" \"report.dtd\">\n")
                .append("<report name=\"rule-coverage\">\n");
        Counters reportCounters = new Counters();
        for (Map.Entry<String, List<ClassEntry>> pkg : packages.entrySet()) {
            xml.append("<package name=\"").append(escape(pkg.getKey())).append("\">\n");
            Counters packageCounters = new Counters();
            for (ClassEntry clazz : pkg.getValue()) {
                clazz.methods.sort(METHOD_ORDER);
                Counters classCounters = writeClass(xml, clazz);
                packageCounters.add(classCounters);
                reportCounters.add(classCounters);
                String sourceFile = clazz.sourceFile;
                if (sourceFile != null) {
                    writeSourceFile(xml, sourceFile, clazz, classCounters);
                }
            }
            packageCounters.append(xml, true);
            xml.append("</package>\n");
        }
        reportCounters.append(xml, true);
        xml.append("</report>\n");

        createParentDirectories(out);
        Files.writeString(out, xml.toString(), StandardCharsets.UTF_8);
    }

    private static Counters writeClass(StringBuilder xml, ClassEntry clazz) {
        xml.append("<class name=\"").append(escape(clazz.name)).append("\"");
        String sourceFile = clazz.sourceFile;
        if (sourceFile != null) {
            xml.append(" sourcefilename=\"").append(escape(sourceFile)).append("\"");
        }
        xml.append(">\n");
        Counters classCounters = new Counters();
        for (MethodEntry method : clazz.methods) {
            Integer line = method.line;
            boolean hasLine = line != null;
            xml.append("<method name=\"").append(escape(method.name))
                    .append("\" desc=\"()V\"");
            if (line != null) {
                xml.append(" line=\"").append(line).append("\"");
            }
            xml.append(">\n");
            Counters methodCounters = new Counters();
            methodCounters.add(method);
            methodCounters.append(xml, hasLine);
            xml.append("</method>\n");
            classCounters.add(methodCounters);
        }
        classCounters.append(xml, true);
        xml.append("</class>\n");
        return classCounters;
    }

    private static void writeSourceFile(StringBuilder xml, String sourceFile, ClassEntry clazz,
            Counters classCounters) {
        xml.append("<sourcefile name=\"").append(escape(sourceFile)).append("\">\n");
        Map<Integer, Boolean> lines = new TreeMap<>();
        for (MethodEntry method : clazz.methods) {
            Integer line = method.line;
            if (line != null) {
                lines.merge(line, method.covered, Boolean::logicalOr);
            }
        }
        for (Map.Entry<Integer, Boolean> line : lines.entrySet()) {
            boolean covered = line.getValue();
            xml.append("<line nr=\"").append(line.getKey()).append("\" mi=\"")
                    .append(covered ? 0 : 1).append("\" ci=\"").append(covered ? 1 : 0)
                    .append("\" mb=\"0\" cb=\"0\"/>\n");
        }
        classCounters.append(xml, true);
        xml.append("</sourcefile>\n");
    }

    private static String sanitizeFileName(String fileName) {
        return fileName.replaceAll("[^A-Za-z0-9]", "_");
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

    private static final class ClassEntry {
        final String name;
        final @Nullable String sourceFile;
        final List<MethodEntry> methods = new ArrayList<>();

        ClassEntry(String name, @Nullable String sourceFile) {
            this.name = name;
            this.sourceFile = sourceFile;
        }
    }

    private record MethodEntry(String name, @Nullable Integer line, boolean covered) {
    }

    private static final class Counters {
        private final Counter instruction = new Counter();
        private final Counter line = new Counter();
        private final Counter method = new Counter();

        void add(MethodEntry entry) {
            int missed = entry.covered ? 0 : 1;
            int covered = entry.covered ? 1 : 0;
            instruction.add(missed, covered);
            method.add(missed, covered);
            if (entry.line != null) {
                line.add(missed, covered);
            }
        }

        void add(Counters other) {
            instruction.add(other.instruction);
            line.add(other.line);
            method.add(other.method);
        }

        void append(StringBuilder xml, boolean includeLine) {
            instruction.append(xml, "INSTRUCTION");
            if (includeLine) {
                line.append(xml, "LINE");
            }
            method.append(xml, "METHOD");
        }
    }

    private static final class Counter {
        private int missed;
        private int covered;

        void add(int missedDelta, int coveredDelta) {
            missed += missedDelta;
            covered += coveredDelta;
        }

        void add(Counter other) {
            add(other.missed, other.covered);
        }

        void append(StringBuilder xml, String type) {
            xml.append("<counter type=\"").append(type).append("\" missed=\"").append(missed)
                    .append("\" covered=\"").append(covered).append("\"/>\n");
        }
    }
}
