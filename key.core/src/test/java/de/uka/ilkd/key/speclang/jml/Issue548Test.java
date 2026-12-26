/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Reproducer for issue #548: more than one model field declared in one line cannot be parsed.
 * <p>
 * {@code //@ model int a, b;} and {@code //@ model int[] c, d;} each declare two model fields. The
 * declaration used to be rejected by the JML parser (`no viable alternative at input 'int a,'`),
 * and the fix splits such a declaration into one field per declarator.
 */
class Issue548Test {

    @Test
    void multipleModelFieldsInOneDeclaration() throws Exception {
        Path problem = Path.of(
            Objects.requireNonNull(
                Issue548Test.class.getResource("/testcase/issues/548/problem.key"),
                "the testcase must be on the classpath").toURI());
        KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null);
        try {
            for (String name : new String[] { "a", "b", "c", "d" }) {
                Objects.requireNonNull(env.getJavaInfo().getAttribute(name, "Test"),
                    "model field '" + name + "' from the multi-declarator declaration is missing");
            }
        } finally {
            env.dispose();
        }
    }
}
