/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1565: a syntax error in a loop specification does not produce an error.
 * <p>
 * {@code A.java} uses {@code accessible \everything;} inside a loop specification, where only
 * {@code loop_invariant}, {@code decreases}, {@code determines}, {@code separates} and
 * {@code assignable} are allowed (see {@code JmlParser.g4}, {@code loop_specification}). Instead of
 * reporting the unknown keyword, KeY loads the file without a diagnostic and drops the whole loop
 * specification: auto mode stops at the loop with an open goal and never applies a loop rule, so
 * the invariant is silently lost.
 * <p>
 * The expected behaviour is an error message (e.g. "Unknown keyword \"accessible\" in loop
 * specification") when the problem is loaded.
 */
class Issue1565Test {

    private static Path testcase() throws Exception {
        Path p = Paths.get(Objects.requireNonNull(
            Issue1565Test.class.getResource("/testcase/issues/1565"),
            "the testcase directory must be on the classpath").toURI());
        assertTrue(Files.isDirectory(p), "missing testcase directory: " + p);
        return p;
    }

    private static String causeMessages(Throwable t) {
        StringBuilder sb = new StringBuilder();
        for (Throwable c = t; c != null; c = c.getCause()) {
            if (c.getMessage() != null) {
                sb.append(c.getMessage()).append(' ');
            }
        }
        return sb.toString();
    }

    @Test
    void accessibleInLoopSpecificationIsRejected() throws Exception {
        Path dir = testcase();
        ProblemLoaderException ex = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(dir, null, null, null));
        String messages = causeMessages(ex);
        assertTrue(messages.contains("accessible"),
            "the diagnostic must name the misplaced keyword, but was: " + messages);
    }
}
