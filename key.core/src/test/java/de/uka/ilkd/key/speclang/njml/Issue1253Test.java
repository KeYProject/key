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
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.DependencyContract;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests for issue #1253: an accessible clause at the start of a specification case is a clause of
 * that specification case. {@code Test.java} is the file attached to the issue.
 */
// JUnit creates the test state before the tests run; the Initialization Checker cannot
// see that lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
class Issue1253Test {
    private static KeYEnvironment<?> env;

    @BeforeAll
    static void load() throws Exception {
        Path dir = Paths.get(Objects.requireNonNull(
            Issue1253Test.class.getResource("/testcase/issues/1253"),
            "the testcase directory must be on the classpath").toURI());
        assertTrue(Files.isDirectory(dir), "missing testcase directory: " + dir);
        env = KeYEnvironment.load(dir, null, null, null);
    }

    @AfterAll
    static void dispose() {
        env.dispose();
    }

    /**
     * Returns the number of contracts of the given kind whose target is the given method.
     *
     * @param method the method as {@code Class::name}
     * @param kind the contract class
     * @return the number of such contracts
     */
    private static long count(String method, Class<? extends Contract> kind) {
        return env.getServices().getSpecificationRepository().getAllContracts().stream()
                .filter(kind::isInstance)
                .filter(contract -> contract.getTarget().name().toString().equals(method))
                .count();
    }

    @Test
    void accessibleClauseAloneFormsOneContract() {
        assertEquals(1, count("Test::foo", FunctionalOperationContract.class));
        assertEquals(1, count("Test::foo", DependencyContract.class));
    }

    @Test
    void accessibleClauseBeforeRequiresFormsOneContract() {
        assertEquals(1, count("LeadingAccessible::m", FunctionalOperationContract.class));
        assertEquals(1, count("LeadingAccessible::m", DependencyContract.class));
    }
}
