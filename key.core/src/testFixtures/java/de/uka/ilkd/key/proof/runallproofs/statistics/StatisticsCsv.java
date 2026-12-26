/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.PathMatcher;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Stream;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Reads the statistics tables written by
 * {@link de.uka.ilkd.key.proof.runallproofs.proofcollection.StatisticsFile}.
 */
public final class StatisticsCsv {
    private static final Logger LOGGER = LoggerFactory.getLogger(StatisticsCsv.class);

    private static final int EXPECTED_COLUMNS = 9;
    private static final String NAME_COLUMN = "Name";
    private static final String SUM_ROW = "---SUM---";
    private static final String AVG_ROW = "---AVG---";
    private static final int MAX_SEARCH_DEPTH = 12;

    private StatisticsCsv() {
    }

    /**
     * Reads one statistics table.
     *
     * @param file the table to read
     * @return the rows, in file order
     * @throws IOException if the file cannot be read or contains a malformed row
     */
    public static List<ProofStatistics> read(Path file) throws IOException {
        List<String> lines = Files.readAllLines(file, StandardCharsets.UTF_8);
        List<ProofStatistics> result = new ArrayList<>();
        for (int i = 0; i < lines.size(); i++) {
            String line = lines.get(i);
            if (line.isBlank()) {
                continue;
            }
            String[] columns = line.split("\\|", -1);
            String first = columns[0].strip();
            if (NAME_COLUMN.equals(first) || SUM_ROW.equals(first) || AVG_ROW.equals(first)) {
                continue;
            }
            if (columns.length != EXPECTED_COLUMNS) {
                throw malformed(file, i + 1,
                    "expected " + EXPECTED_COLUMNS + " columns but got " + columns.length);
            }
            try {
                result.add(new ProofStatistics(columns[0], Long.parseLong(columns[1].strip()),
                    Long.parseLong(columns[2].strip()), Long.parseLong(columns[3].strip()),
                    Long.parseLong(columns[4].strip()), Long.parseLong(columns[5].strip()),
                    Long.parseLong(columns[8].strip()), parseClosed(columns[6].strip())));
            } catch (IllegalArgumentException e) {
                throw malformed(file, i + 1, e.getMessage());
            }
        }
        return result;
    }

    /**
     * Reads the statistics table for one suite below a root directory. Only file names are
     * matched, so a suite-specific pattern such as {@code runStatistics_wd.csv} selects exactly
     * one suite even when several artifact trees are unpacked below the same root. More than one
     * matching file is rejected: reading several runs together would double every value.
     *
     * @param root the directory to search
     * @param fileNameGlob glob matched against each file name
     * @return the rows of the single matching file
     * @throws IOException if the root is missing, several files match, or a file cannot be read
     */
    public static List<ProofStatistics> collect(Path root, String fileNameGlob)
            throws IOException {
        if (!Files.isDirectory(root)) {
            throw new IOException("statistics directory does not exist: " + root);
        }
        PathMatcher matcher = FileSystems.getDefault().getPathMatcher("glob:" + fileNameGlob);
        List<Path> files;
        try (Stream<Path> stream = Files.find(root, MAX_SEARCH_DEPTH,
            (path, attributes) -> attributes.isRegularFile()
                    && matcher.matches(path.getFileName()))) {
            files = stream.sorted().toList();
        }
        if (files.size() > 1) {
            throw new IOException("expected one statistics file matching " + fileNameGlob
                + " under " + root + " but found " + files.size() + ": " + files);
        }
        if (files.isEmpty()) {
            LOGGER.warn("No statistics file found under {} matching {}", root, fileNameGlob);
            return List.of();
        }
        List<ProofStatistics> result = read(files.get(0));
        if (result.isEmpty()) {
            LOGGER.warn("No statistics rows found in {}", files.get(0));
        }
        return result;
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
