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
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Soundness regression tests for {@code instanceof} patterns.
 *
 * <p>
 * Each test pairs a program with the formula that holds in Java and the formula that does not. The
 * former must be provable and the latter must stay open. If a pattern binding is reconstructed by
 * re-evaluating an expression, or reads a stale value, the "false" formula becomes provable.
 *
 * <p>
 * The cases are taken from the soundness review of the pattern stack; they cover the subject
 * evaluation, the binding value in boolean combinations, the after-{@code if} scope, the loop
 * guard, {@code continue} with {@code finally}, and record patterns.
 */
class PatternSoundnessTest {

    private static final String SOURCES = """
            public class A {
                public int g;
                public A next;
            }
            """;

    private static final String DEMOS = """
            public class Demos {
                public static Object id(Object o) {
                    return o;
                }
            }
            """;

    private static final String RECORD = "public record R(Object c) { }\n";

    @TempDir
    static Path tempDir;

    @BeforeAll
    static void writeSources() throws Exception {
        Path src = tempDir.resolve("src");
        Files.createDirectories(src);
        Files.writeString(src.resolve("A.java"), SOURCES);
        Files.writeString(src.resolve("Demos.java"), DEMOS);
        Files.writeString(src.resolve("R.java"), RECORD);
    }

    @Test
    void subjectIsEvaluatedOnce() throws Exception {
        String program = """
                Object[] a = new Object[2];
                a[0] = new A();
                a[1] = new A();
                int i = 0;
                if (a[i++] instanceof A x) { }
                obs = i;
                """;
        // the correct value is covered by the InstanceOfPattern examples; the soundness
        // property tested here is that the wrong value must not be provable
        assertOpen(program, "obs != 1", true);
    }

    @Test
    void bindingUsesTheMatchedValue() throws Exception {
        String program = """
                Object o = new A();
                rb = false;
                if (o instanceof A x && (o = null) == null) {
                    rb = (x == null);
                }
                """;
        assertProvable(program, "rb = FALSE", true);
        assertOpen(program, "rb = TRUE", true);
    }

    @Test
    void spuriousClassCastAfterRightOperand() throws Exception {
        String program = """
                Object o = new A();
                if (o instanceof A x && (o = new Object()) != null) { }
                """;
        assertProvable(program, "true", true);
        assertOpen(program, "false", true);
    }

    @Test
    void doContinueCompletesNormally() throws Exception {
        String program = """
                Object o = new Object();
                if (!(o instanceof A x)) {
                    do { continue; } while (false);
                }
                """;
        assertProvable(program, "true", true);
        assertOpen(program, "false", true);
    }

    @Test
    void assertFalseCompletesNormallyWhenAssertionsAreOff() throws Exception {
        String program = """
                Object o = new Object();
                if (!(o instanceof A x)) {
                    assert false;
                }
                """;
        assertProvable(program, "true", false);
        assertOpen(program, "false", false);
    }

    @Test
    void continueRunsFinallyBeforeTheLoopGuard() throws Exception {
        String program = """
                Object o = new A();
                obs = 0;
                while (Demos.id(o) instanceof A x) {
                    obs = obs + 1;
                    try { continue; } finally { o = null; }
                }
                """;
        assertProvable(program, "obs = 1", true);
        assertOpen(program, "obs != 1", true);
    }

    @Test
    void recordSubjectIsEvaluatedOnce() throws Exception {
        String program = """
                R r = new R(new A());
                Object[] a = new Object[2];
                a[0] = r;
                a[1] = r;
                int i = 0;
                if (a[i++] instanceof R(A x)) { }
                obs = i;
                """;
        assertOpen(program, "obs != 1", true);
    }

    @Test
    void u01_ifAbortThenReevaluates() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static int u01() {
                        Object[] arr = new Object[2];
                        arr[0] = new A();
                        arr[1] = new A();
                        int i = 0;
                        if (arr[i++] instanceof A a) {
                            return i;
                        }
                        return 0;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result != 1"), "u01");
        assertClosingContract(template.formatted("\\result == 1"), "u01-true");
    }

    @Test
    void u02_ifAbortAfterReevaluates() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static int u02() {
                        Object[] arr = new Object[2];
                        arr[0] = new A();
                        arr[1] = new A();
                        int i = 0;
                        if (!(arr[i++] instanceof A a)) {
                            return 0;
                        }
                        return i;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result != 1"), "u02");
        assertClosingContract(template.formatted("\\result == 1"), "u02-true");
    }

    @Test
    void u03_ifAbortStaleBinding() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static boolean u03() {
                        Object o = new A();
                        if (o instanceof A a && (o = null) == null) {
                            return a == null;
                        }
                        return false;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result"), "u03");
        assertClosingContract(template.formatted("!\\result"), "u03-true");
    }

    @Test
    void u04_ifAbortSpuriousClassCast() throws Exception {
        String open = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public behavior
                      @   ensures false;
                      @   signals (Throwable t) true;
                      @*/
                    public static void u04() {
                        Object o = new A();
                        if (o instanceof A a && (o = new Object()) != null) {
                            return;
                        }
                    }
                }
                """;
        assertOpenContract(open, "u04");
        String closing = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures true;
                      @*/
                    public static void u04() {
                        Object o = new A();
                        if (o instanceof A a && (o = new Object()) != null) {
                            return;
                        }
                    }
                }
                """;
        assertClosingContract(closing, "u04-true");
    }

    @Test
    void u05_whileReevaluates() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static int u05() {
                        Object[] arr = new Object[3];
                        arr[0] = new A();
                        arr[1] = new A();
                        arr[2] = new Object();
                        int i = 0;
                        int n = 0;
                        while (arr[i++] instanceof A a) {
                            n++;
                        }
                        return n;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result != 2"), "u05");
        assertClosingContract(template.formatted("\\result == 2"), "u05-true");
    }

    @Test
    void u06_whileStaleBinding() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static boolean u06() {
                        Object o = new A();
                        A r = new A();
                        while (o instanceof A a && (o = null) == null) {
                            r = a;
                        }
                        return r == null;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result"), "u06");
        assertClosingContract(template.formatted("!\\result"), "u06-true");
    }

    @Test
    void u07_recordIfAbortReevaluates() throws Exception {
        String source = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    public static record R(Object c) { }
                    /*@ public normal_behavior
                      @   ensures \\result != 1;
                      @*/
                    public static int u07() {
                        R r = new R(new A());
                        Object[] arr = new Object[4];
                        arr[0] = r;
                        arr[1] = r;
                        arr[2] = r;
                        arr[3] = r;
                        int i = 0;
                        if (arr[i++] instanceof R(A x)) {
                            return i;
                        }
                        return 0;
                    }
                }
                """;
        assertOpenContract(source, "u07");
    }

    @Test
    void u08_recordIfAbortNoMatchException() throws Exception {
        String source = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    public static record T(A c) {
                        public A c() {
                            A z = null;
                            return z.next;
                        }
                    }
                    /*@ public exceptional_behavior
                      @   signals_only NullPointerException;
                      @*/
                    public static void u08() {
                        Object o = new T(new A());
                        if (o instanceof T(A x)) {
                            return;
                        }
                    }
                }
                """;
        assertLoadRejected(source, "explicit accessor");
    }

    @Test
    void u13_generatedNamedAccessorDoesNotCount() throws Exception {
        String source = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    @interface Generated { }
                    public static record G(A c) {
                        @Generated
                        public A c() {
                            A z = null;
                            return z.next;
                        }
                    }
                    /*@ public exceptional_behavior
                      @   signals_only NullPointerException;
                      @*/
                    public static void m() {
                        Object o = new G(new A());
                        if (o instanceof G(A x)) { }
                    }
                }
                """;
        assertLoadRejected(source, "explicit accessor");
    }

    @Test
    void u11_forReevaluates() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static int u11() {
                        Object[] arr = new Object[3];
                        arr[0] = new A();
                        arr[1] = new A();
                        arr[2] = new Object();
                        int i = 0;
                        int n = 0;
                        for (int k = 0; arr[i++] instanceof A a; k++) {
                            n++;
                        }
                        return n;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result != 2"), "u11");
        assertClosingContract(template.formatted("\\result == 2"), "u11-true");
    }

    @Test
    void u12_doReevaluates() throws Exception {
        String template = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    /*@ public normal_behavior
                      @   ensures %s;
                      @*/
                    public static int u12() {
                        Object[] arr = new Object[3];
                        arr[0] = new A();
                        arr[1] = new A();
                        arr[2] = new Object();
                        int i = 0;
                        int n = 0;
                        do {
                            n++;
                        } while (arr[i++] instanceof A a);
                        return n;
                    }
                }
                """;
        assertOpenContract(template.formatted("\\result != 3"), "u12");
        assertClosingContract(template.formatted("\\result == 3"), "u12-true");
    }

    @Test
    void u14_recordWithOwnAccessorIsRejectedAtLoadTime() throws Exception {
        String source = """
                public class Demos {
                    public static class A { public int g; public A next; }
                    public static record T(A c) {
                        public A c() {
                            A z = null;
                            return z.next;
                        }
                    }
                    /*@ public exceptional_behavior
                      @   signals_only NullPointerException;
                      @*/
                    public static void u14() {
                        Object o = new T(new A());
                        if (o instanceof T(A x)) { }
                    }
                }
                """;
        assertLoadRejected(source, "explicit accessor");
    }

    private void assertOpenContract(String source, String label) throws Exception {
        assertFalse(proveContract(source), () -> "The contract must stay open for " + label
            + ":\n" + source);
    }

    private void assertClosingContract(String source, String label) throws Exception {
        assertTrue(proveContract(source), () -> "The contract must close for " + label + ":\n"
            + source);
    }

    private void assertLoadRejected(String source, String expectedMessage) throws Exception {
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
        Path dir = Files.createTempDirectory(tempDir, "reject");
        Path file = dir.resolve("Demos.java");
        Files.writeString(file, source);
        Throwable thrown = assertThrows(Throwable.class, () -> {
            KeYEnvironment<?> environment = KeYEnvironment.load(file);
            environment.dispose();
        });
        StringBuilder messages = new StringBuilder();
        for (Throwable t = thrown; t != null; t = t.getCause()) {
            messages.append(t.getMessage()).append('\n');
        }
        assertTrue(messages.toString().contains(expectedMessage),
            () -> "Expected load failure containing '" + expectedMessage + "' but was:\n"
                + messages);
    }

    private boolean proveContract(String source) throws Exception {
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
        Path dir = Files.createTempDirectory(tempDir, "contract");
        Path file = dir.resolve("Demos.java");
        Files.writeString(file, source);
        KeYEnvironment<?> environment = KeYEnvironment.load(file);
        try {
            var contract = environment.getProofContracts().getFirst();
            Proof proof =
                environment.createProof(contract.createProofObl(environment.getInitConfig()));
            var props = proof.getSettings().getStrategySettings().getActiveStrategyProperties();
            props.setProperty(StrategyProperties.LOOP_OPTIONS_KEY,
                StrategyProperties.LOOP_SCOPE_EXPAND);
            props.setProperty(StrategyProperties.METHOD_OPTIONS_KEY,
                StrategyProperties.METHOD_EXPAND);
            proof.setActiveStrategy(proof.getActiveStrategyFactory().create(proof, props));
            ProofStarter starter = new ProofStarter(false);
            starter.setMaxRuleApplications(50_000);
            starter.init(proof);
            starter.start();
            return proof.closed();
        } finally {
            environment.dispose();
        }
    }

    private void assertProvable(String program, String formula, boolean assertions)
            throws Exception {
        assertTrue(prove(program, formula, assertions),
            () -> "Expected the proof to close for:\n" + program + "\nFormula: " + formula);
    }

    private void assertOpen(String program, String formula, boolean assertions) throws Exception {
        assertFalse(prove(program, formula, assertions),
            () -> "The formula must not be provable:\n" + program + "\nFormula: " + formula);
    }

    private boolean prove(String program, String formula, boolean assertions) throws Exception {
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
        Path dir = Files.createTempDirectory(tempDir, "case");
        Path src = dir.resolve("src");
        Files.createDirectories(src);
        Files.writeString(src.resolve("A.java"), SOURCES);
        Files.writeString(src.resolve("Demos.java"), DEMOS);
        Files.writeString(src.resolve("R.java"), RECORD);
        Path key = dir.resolve("case.key");
        Files.writeString(key, """
                \\profile "Java Profile";
                \\settings {
                    "Choice" : {
                        "runtimeExceptions" : "runtimeExceptions:allow",
                        "assertions" : "assertions:%s"
                    },
                    "Strategy" : {
                        "options" : {
                            "METHOD_OPTIONS_KEY" : "METHOD_EXPAND",
                            "LOOP_OPTIONS_KEY" : "LOOP_SCOPE_EXPAND"
                        }
                    }
                }
                \\javaSource "src";
                \\programVariables { int obs; boolean rb; }
                \\problem {
                    \\<{
                %s
                    }\\> %s
                }
                """.formatted(assertions ? "on" : "off", program, formula));

        KeYEnvironment<?> environment = KeYEnvironment.load(key);
        try {
            Proof proof = environment.getLoadedProof();
            ProofStarter starter = new ProofStarter(false);
            starter.setMaxRuleApplications(50_000);
            starter.init(proof);
            starter.start();
            return proof.closed();
        } finally {
            environment.dispose();
        }
    }
}
