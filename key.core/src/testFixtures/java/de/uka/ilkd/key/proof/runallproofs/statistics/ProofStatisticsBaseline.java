/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;

/**
 * The committed reference values for the proof-statistics gate, stored as a pipe-separated
 * table.
 *
 * <p>
 * The header is {@code Suite|Name|Nodes|Total rule apps|Branches|Closed}. Entries are kept
 * sorted by suite and name so updates produce small, reviewable diffs.
 */
public final class ProofStatisticsBaseline {
    private static final String HEADER = "Suite|Name|Nodes|Total rule apps|Branches|Closed";
    private static final int COLUMNS = 6;

    /** One proof's reference complexity. */
    public record Entry(String suite, String name, long nodes, long ruleApps, long branches,
            boolean closed) {
    }

    private final List<Entry> entries;

    private ProofStatisticsBaseline(List<Entry> entries) {
        this.entries = List.copyOf(entries);
    }

    /**
     * @return an empty baseline
     */
    public static ProofStatisticsBaseline empty() {
        return new ProofStatisticsBaseline(List.of());
    }

    /**
     * Loads a baseline. A missing or empty file is treated as empty so the module's
     * {@code updateProofStatisticsBaseline} task can create it.
     *
     * @param file the CSV file
     * @return the loaded baseline
     * @throws IOException if the file is malformed or unreadable
     */
    public static ProofStatisticsBaseline load(Path file) throws IOException {
        if (!Files.exists(file)) {
            return empty();
        }
        List<String> lines = Files.readAllLines(file, StandardCharsets.UTF_8);
        List<Entry> loaded = new ArrayList<>();
        boolean headerSeen = false;
        for (int i = 0; i < lines.size(); i++) {
            String line = lines.get(i);
            if (line.isBlank()) {
                continue;
            }
            String[] columns = line.split("\\|", -1);
            if (!headerSeen) {
                if (columns.length != COLUMNS || !HEADER.equals(line)) {
                    throw malformed(file, i + 1,
                        "expected header '" + HEADER + "' but got '" + line + "'");
                }
                headerSeen = true;
                continue;
            }
            if (columns.length != COLUMNS) {
                throw malformed(file, i + 1,
                    "expected " + COLUMNS + " columns but got " + columns.length);
            }
            try {
                loaded.add(new Entry(columns[0], columns[1], Long.parseLong(columns[2]),
                    Long.parseLong(columns[3]), Long.parseLong(columns[4]),
                    parseClosed(columns[5])));
            } catch (IllegalArgumentException e) {
                throw malformed(file, i + 1, e.getMessage());
            }
        }
        return new ProofStatisticsBaseline(loaded);
    }

    /**
     * @param suite the suite name
     * @return the entries of that suite, sorted by name
     */
    public List<Entry> entries(String suite) {
        return entries.stream().filter(entry -> entry.suite().equals(suite))
                .sorted(Comparator.comparing(Entry::name)).toList();
    }

    /**
     * Replaces one suite with the given run, preserving every other suite.
     *
     * @param suite the suite to replace
     * @param current the current rows of that suite
     * @return a new baseline
     */
    public ProofStatisticsBaseline withSuite(String suite, List<ProofStatistics> current) {
        List<Entry> updated = new ArrayList<>();
        for (Entry entry : entries) {
            if (!entry.suite().equals(suite)) {
                updated.add(entry);
            }
        }
        for (ProofStatistics statistics : StatisticsKey.index(current).values()) {
            updated.add(new Entry(suite, statistics.name(), statistics.nodes(),
                statistics.totalRuleApps(), statistics.branches(), statistics.closed()));
        }
        return new ProofStatisticsBaseline(updated);
    }

    /**
     * Writes the baseline as CSV, sorted by suite then name.
     *
     * @param file the target file
     * @throws IOException if the file cannot be written
     */
    public void write(Path file) throws IOException {
        Path parent = file.toAbsolutePath().getParent();
        if (parent != null) {
            Files.createDirectories(parent);
        }
        StringBuilder content = new StringBuilder(HEADER).append('\n');
        entries.stream().sorted(Comparator.comparing(Entry::suite).thenComparing(Entry::name))
                .forEach(entry -> content.append(entry.suite()).append('|')
                        .append(entry.name()).append('|').append(entry.nodes()).append('|')
                        .append(entry.ruleApps()).append('|').append(entry.branches())
                        .append('|').append(entry.closed() ? 1 : 0).append('\n'));
        Files.writeString(file, content.toString(), StandardCharsets.UTF_8);
    }

    private static boolean parseClosed(String value) {
        return switch (value) {
            case "1", "true", "TRUE" -> true;
            case "0", "false", "FALSE" -> false;
            default -> throw new IllegalArgumentException("invalid Closed value: " + value);
        };
    }

    private static IOException malformed(Path file, int line, String message) {
        return new IOException(file + ":" + line + ": " + message);
    }
}
