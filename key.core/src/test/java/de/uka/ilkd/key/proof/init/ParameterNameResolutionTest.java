/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;

/**
 * Resolution of method-parameter names that look special to KeY.
 */
class ParameterNameResolutionTest {

    private static void load(String dir) throws Exception {
        Path p = Paths.get(
            Objects.requireNonNull(ParameterNameResolutionTest.class.getResource(dir),
                "the test directory " + dir + " must exist").toURI());
        KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(p, null, null, null);
        env.dispose();
    }

    /**
     * Regression guard for issue #1119: a method parameter named {@code result} (which can also be
     * referred to via {@code \result}) used to fail with "Name already in namespace: result". This
     * now loads fine; the test guards against a reintroduction.
     */
    @Test
    void parameterNamedResultResolves() {
        assertDoesNotThrow(() -> load("issue1119"));
    }

    /**
     * Issue #329: a JML reference to a parameter whose name ends in {@code _<digits>} (e.g.
     * {@code para_0}) failed with "Cannot resolve 'para_0'". Root cause: {@code
     * VariableNamer.parseName} decoded the {@code _<digits>} suffix as a uniquification index, and
     * since index 0 is written without a suffix, the parameter was silently created as {@code
     * para}. The parser now keeps the identifier spelling whenever the split does not reproduce it.
     */
    @Test
    void parameterEndingInUnderscoreDigitResolves() {
        assertDoesNotThrow(() -> load("issue329"));
    }

    /**
     * Review case for #329: the parameter is named like the method's base name plus {@code _0}.
     * The identifier must not be rewritten to {@code para}.
     */
    @Test
    void parameterEndingInUnderscoreDigitKeepsSpelling() {
        assertDoesNotThrow(() -> load("issue329b"));
    }
}
