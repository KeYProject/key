/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import org.jspecify.annotations.NullMarked;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Command-line entry point that merges rule-coverage fragments from one or more root directories
 * and writes the aggregate JSON, HTML, and XML reports.
 */
@NullMarked
public final class RuleCoverageReportMain {
    private static final Logger LOGGER = LoggerFactory.getLogger(RuleCoverageReportMain.class);
    private static final String USAGE =
        "Usage: RuleCoverageReportMain <outputDir> <fragmentDir>...";

    private RuleCoverageReportMain() {
    }

    /**
     * Returns the command-line usage message.
     *
     * @return the usage string
     */
    static String usage() {
        return USAGE;
    }

    /**
     * Runs the report merger from command-line arguments.
     *
     * @param args {@code <outputDir> <fragmentDir>...}
     * @throws IOException if reading fragments or writing the report fails
     */
    public static void main(String[] args) throws IOException {
        if (args.length < 2) {
            LOGGER.error(USAGE);
            return;
        }
        Path outDir = Path.of(args[0]);
        List<Path> fragmentRoots = new ArrayList<>();
        for (int i = 1; i < args.length; i++) {
            fragmentRoots.add(Path.of(args[i]));
        }
        run(outDir, fragmentRoots);
    }

    /**
     * Merges all fragments below the given roots and writes the three report files into
     * {@code outDir}.
     *
     * @param outDir directory receiving {@code rule-coverage.json}, {@code .html}, and {@code .xml}
     * @param fragmentRoots directories that may contain fragment JSON files
     * @throws IOException if reading fragments or writing a report fails
     */
    public static void run(Path outDir, List<Path> fragmentRoots) throws IOException {
        List<RuleCoverageFragment> fragments = new ArrayList<>();
        for (Path fragmentRoot : fragmentRoots) {
            fragments.addAll(RuleCoverageReport.readFragments(fragmentRoot));
        }
        RuleCoverageReport report = RuleCoverageReport.merge(fragments);
        Files.createDirectories(outDir);
        RuleCoverageWriters.writeJson(report, outDir.resolve("rule-coverage.json"));
        RuleCoverageWriters.writeHtml(report, outDir.resolve("rule-coverage.html"));
        RuleCoverageXmlWriter.write(report, outDir.resolve("rule-coverage.xml"));
        LOGGER.info("Wrote rule coverage report for {} proofs and {} rules to {}",
            report.perProof().size(), report.universe().size(), outDir);
    }
}
