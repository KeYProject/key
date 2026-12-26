/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Reproducer for issue #779: loading two Java files that declare the same class used to merge them
 * silently. It is now a load error, because one of the two implementations would otherwise be
 * verified without the user noticing.
 */
class Issue779Test {

    @Test
    void duplicateClassDeclarationFailsTheLoad() throws Exception {
        Path problem = Path.of(Objects.requireNonNull(
            Issue779Test.class.getResource("/testcase/issues/779/problem.key"),
            "problem resource").toURI());

        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem, null, null, null));

        assertThat(messageChain(exception)).contains("Duplicate class 'A'").contains("A.java")
                .contains("A2.java");
    }

    private static String messageChain(Throwable throwable) {
        StringBuilder messages = new StringBuilder();
        for (Throwable current = throwable; current != null; current = current.getCause()) {
            messages.append(current.getMessage()).append('\n');
        }
        return messages.toString();
    }
}
