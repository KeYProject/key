/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.nio.file.Path;
import java.util.Objects;

import com.fasterxml.jackson.databind.ObjectMapper;
import org.jspecify.annotations.NullMarked;

/** Reads and writes {@link RuleCoverageFragment} JSON files. */
@NullMarked
public final class RuleCoverageJson {
    private static final ObjectMapper MAPPER = new ObjectMapper();

    private RuleCoverageJson() {
    }

    /**
     * Writes a fragment as pretty-printed JSON.
     *
     * @param path target file
     * @param fragment fragment to write
     * @throws IOException if writing fails
     */
    public static void write(Path path, RuleCoverageFragment fragment) throws IOException {
        MAPPER.writerWithDefaultPrettyPrinter().writeValue(path.toFile(), fragment);
    }

    /**
     * Reads a fragment from JSON.
     *
     * @param path source file
     * @return the read fragment
     * @throws IOException if reading or parsing fails
     */
    public static RuleCoverageFragment read(Path path) throws IOException {
        return Objects.requireNonNull(MAPPER.readValue(path.toFile(), RuleCoverageFragment.class),
            "fragment");
    }
}
