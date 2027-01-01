/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;


/// Tests the JLS 6.3.1.5 flow scoping of pattern variables. A pattern variable introduced in an
/// `instanceof` pattern is in scope after an `if` statement if the then branch cannot complete
/// normally.
class InstanceOfPatternFlowScopingTest {
    @BeforeAll
    static void enableJml() {
        // keep the test independent of test ordering: other tests may have changed the global
        // proof settings (strategy) or disabled JML
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(new StrategyProperties());
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }


    private static void prove(Path source) throws Exception {
        KeYEnvironment<?> environment = KeYEnvironment.load(source);
        try {
            var contract = environment.getProofContracts().getFirst();
            Proof proof =
                environment.createProof(contract.createProofObl(environment.getInitConfig()));
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();

            assertTrue(proof.closed(),
                () -> "Proof did not close. Open goals: " + proof.openGoals());
        } finally {
            environment.dispose();
        }
    }

    @Test
    void patternVariableIsInScopeAfterAbortingThenBranch(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("FlowScoping.java");
        Files.writeString(source, """
                public class FlowScoping {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static boolean m(Object o) {
                        if (!(o instanceof String s)) {
                            return false;
                        }
                        return s.isEmpty();
                    }
                }
                """);

        prove(source);
    }

    /// Two patterns may bind the same name in separate scopes; each scope gets its own variable
    /// with the pattern's declared type. A shared variable would surface when the second scope
    /// calls a method of its own type (here {@code Integer.intValue}).
    @Test
    void sameNameInSeparateScopes(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("SameName.java");
        Files.writeString(source, """
                public class SameName {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m(Object x, Object z) {
                        if (x instanceof String y) {
                            y.isEmpty();
                        }
                        if (z instanceof Integer y) {
                            y.intValue();
                        }
                    }
                }
                """);

        KeYEnvironment<?> environment = KeYEnvironment.load(source);
        environment.dispose();
    }

    @Test
    void declarationInitializerUsesTheBinding(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("DeclarationInitializer.java");
        Files.writeString(source, """
                public class DeclarationInitializer {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static boolean m(Object o) {
                        boolean b = o instanceof String s && s.length() > 0;
                        return b;
                    }
                }
                """);

        prove(source);
    }

    @Test
    void laterLocalMayReuseThePatternVariableName(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("LaterLocal.java");
        Files.writeString(source, """
                public class LaterLocal {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static boolean m(Object o) {
                        if (o instanceof String x) { }
                        String x = "fresh";
                        return x.isEmpty();
                    }
                }
                """);

        prove(source);
    }

    @Test
    void fieldAccessOnPatternVariable(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("FieldAccess.java");
        Files.writeString(source, """
                public class FieldAccess {
                    static class A {
                        int g;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m(Object o) {
                        if (o instanceof A a) {
                            return a.g;
                        }
                        return 0;
                    }
                }
                """);

        prove(source);
    }

    @Test
    void patternVariableInTernaryTrueBranch(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("Conditional.java");
        Files.writeString(source, """
                public class Conditional {
                    static class A {
                        int g;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static boolean m(Object o) {
                        return (o instanceof A a) ? a.g > 0 : false;
                    }
                }
                """);

        prove(source);
    }

    @Test
    void fieldAccessAfterAbortingThenBranch(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("FieldAfterIf.java");
        Files.writeString(source, """
                public class FieldAfterIf {
                    static class A { int g; }

                    /*@ normal_behavior
                      @ requires o instanceof A && ((A) o).g == 5;
                      @ ensures \\result == 5;
                      @*/
                    public static int m(Object o) {
                        if (!(o instanceof A a)) {
                            return -1;
                        }
                        return a.g;
                    }
                }
                """);

        prove(source);
    }

    @Test
    void jmlAssertAfterAbortingThenBranchLoads(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("JmlAfterIf.java");
        Files.writeString(source, """
                public class JmlAfterIf {
                    static class A {
                        int g;
                        int get() { return g; }
                    }

                    /*@ normal_behavior
                      @ requires o instanceof A && ((A) o).g == 5;
                      @ ensures \\result == 5;
                      @*/
                    public static int m(Object o) {
                        if (!(o instanceof A a)) {
                            return -1;
                        }
                        //@ assert a != null;
                        return a.get();
                    }
                }
                """);

        KeYEnvironment<?> environment = KeYEnvironment.load(source);
        try {
            assertNotNull(environment.getProofContracts().getFirst());
        } finally {
            environment.dispose();
        }
    }

    @Test
    void reviewConditionalSourceIsAccepted(@TempDir Path tempDir) throws Exception {
        Path source = tempDir.resolve("ReviewConditional.java");
        Files.writeString(source, """
                public class ReviewConditional {
                    static class A { }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static Object m(Object o) {
                        return (o instanceof A a) ? a : null;
                    }
                }
                """);

        KeYEnvironment<?> environment = KeYEnvironment.load(source);
        try {
            assertNotNull(environment.getProofContracts().getFirst());
        } finally {
            environment.dispose();
        }
    }
}
