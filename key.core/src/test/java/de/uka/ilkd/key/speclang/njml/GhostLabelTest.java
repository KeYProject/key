/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.statement.GhostLabelStatement;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

class GhostLabelTest {
    private static Path resource(String name) {
        return HelperClassForTests.TESTCASE_DIRECTORY.resolve("ghostlabel").resolve(name);
    }

    @Test
    void parsesGhostLabelStatement() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(resource("structure/Structure.java"))) {
            var kjt = env.getJavaInfo().getAllKeYJavaTypes().stream()
                    .filter(it -> "Structure".equals(it.getFullName())).findFirst().orElseThrow();
            IProgramMethod method =
                env.getJavaInfo().getAllProgramMethodsLocallyDeclared(kjt).stream()
                        .filter(it -> "run".equals(it.getName())).findFirst().orElseThrow();

            JavaASTCollector collector =
                new JavaASTCollector(method.getBody(), GhostLabelStatement.class);
            collector.start();

            assertEquals(1, collector.getNodes().size());
            assertEquals("mark", ((GhostLabelStatement) collector.getNodes().head()).getLabel());
        }
    }
}
