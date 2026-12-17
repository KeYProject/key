/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/// Initializers of JML fields that KeY does not execute are reported. A ghost field has an
/// initializer like a Java field (JML RM §3.5); a model field has none (JML RM §17.2).
public class GhostFieldInitializerTest {
    private static String loadFailure(String folder) {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(HelperClassForTests.TESTCASE_DIRECTORY
                    .resolve("ghostFields/" + folder + "/problem.key"),
                null, null, null));
        StringBuilder messages = new StringBuilder();
        for (Throwable cause = exception; cause != null; cause = cause.getCause()) {
            messages.append(cause.getMessage()).append('\n');
        }
        return messages.toString();
    }

    @Test
    void initializerOfAModelFieldFailsTheLoad() {
        String messages = loadFailure("model-initializer");
        assertTrue(messages.contains("The model field m has an initializer"),
            "M.java declares a model field with an initializer, but got " + messages);
    }

    @Test
    void initializerOfAnInstanceGhostFieldOfAnInterfaceFailsTheLoad() {
        String messages = loadFailure("interface-instance-initializer");
        assertTrue(messages.contains(
            "KeY does not support the initializer of the instance ghost field g of an interface"),
            "I.java declares an instance ghost field with an initializer, but got " + messages);
    }
}
