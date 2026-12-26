/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.op.IProgramMethod;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * Regression test for guardless {@code for} loops with JML loop contracts.
 */
class LoopContractGuardlessTest {

    @Test
    void guardlessForLoopContractConstructs(@TempDir Path tempDir) throws Exception {
        Path javaFile = tempDir.resolve("GuardlessLoopContract.java");
        Files.writeString(javaFile, """
                public class GuardlessLoopContract {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures true;
                      @ assignable \\nothing;
                      @*/
                    public static void loop() {
                        /*@ loop_contract normal_behavior
                          @ requires true;
                          @ ensures true;
                          @ decreases 0;
                          @ assignable \\nothing;
                          @*/
                        for (int i = 0;; i++) {
                        }
                    }
                }
                """);

        try (KeYEnvironment<?> env = KeYEnvironment.load(javaFile)) {
            KeYJavaType kjt = Objects.requireNonNull(
                env.getJavaInfo().getKeYJavaType("GuardlessLoopContract"),
                "the test class must exist");
            IProgramMethod method = Objects.requireNonNull(
                env.getJavaInfo().getProgramMethod(kjt, "loop", ImmutableList.nil(), kjt),
                "the test method must exist");
            StatementBlock body = Objects
                    .requireNonNull(method.getBody(), "the test method must have a body");

            JavaASTCollector collector = new JavaASTCollector(body, LoopStatement.class);
            collector.start();
            LoopStatement loop =
                (LoopStatement) collector.getNodes().head();

            ImmutableSet<LoopContract> contracts =
                env.getSpecificationRepository().getLoopContracts(loop);
            assertFalse(contracts.isEmpty(), "the loop contract must be registered");

            LoopContract contract = contracts.iterator().next();
            Expression guard = contract.getGuard();
            assertNotNull(guard, "a guardless loop must still yield a well-defined guard");
            assertSame(BooleanLiteral.TRUE, guard,
                "the implicit guard of for (;;) must be true");
        }
    }
}
