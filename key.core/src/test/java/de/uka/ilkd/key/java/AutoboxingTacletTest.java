/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the lazy autoboxing taclets and their assignment rules.
 */
class AutoboxingTacletTest {

    @BeforeAll
    static void enableJml() {
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(new StrategyProperties());
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    private static KeYEnvironment<?> environment(String className, String source, Path dir)
            throws Exception {
        Path sub = Files.createDirectories(dir.resolve(className));
        Path file = sub.resolve(className + ".java");
        Files.writeString(file, source);
        return KeYEnvironment.load(file);
    }

    private static Proof proof(String className, String source, Path dir) throws Exception {
        KeYEnvironment<?> env = environment(className, source, dir);
        try {
            var contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getMethodDeclaration().getName().equals("m"))
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no contract for m"));
            Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();
            return proof;
        } finally {
            env.dispose();
        }
    }

    private static Proof prove(String className, String source, Path dir) throws Exception {
        Proof proof = proof(className, source, dir);
        assertTrue(proof.closed(), () -> "Proof did not close. Open goals: " + proof.openGoals());
        return proof;
    }

    private static String clazz(String className, String body) {
        return """
                public class %s {
                    %s
                }
                """.formatted(className, body);
    }

    @Test
    void tacletParserSmoke(@TempDir Path dir) throws Exception {
        KeYEnvironment<?> env = environment("ParserSmoke", clazz("ParserSmoke", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                }
                """), dir);
        try {
            List<String> names =
                env.getInitConfig().getTaclets().stream().map(t -> t.name().toString()).toList();
            assertTrue(names.contains("autoboxing_assignment_unbox"),
                () -> "missing autoboxing_assignment_unbox in " + names.size() + " taclets");
            assertTrue(names.contains("autoboxing_assignment_box"),
                () -> "missing autoboxing_assignment_box");
            assertTrue(names.contains("autoboxing_static_assignment_unbox"),
                () -> "missing autoboxing_static_assignment_unbox");
            assertTrue(names.contains("autoboxing_static_assignment_box"),
                () -> "missing autoboxing_static_assignment_box");
            assertTrue(names.contains("autoboxing_binary_add_left_wrapper"),
                () -> "missing autoboxing_binary_add_left_wrapper");
            assertTrue(names.contains("autoboxing_binary_equal_left_wrapper"),
                () -> "missing autoboxing_binary_equal_left_wrapper");
            assertTrue(names.contains("autoboxing_unary_minus"),
                () -> "missing autoboxing_unary_minus");
            assertTrue(names.contains("autoboxing_assignment_expression_box"),
                () -> "missing autoboxing_assignment_expression_box");
            assertTrue(names.contains("autoboxing_cast_boxing"),
                () -> "missing autoboxing_cast_boxing");
            assertTrue(names.contains("autoboxing_cast_unboxing_simple"),
                () -> "missing autoboxing_cast_unboxing_simple");
            assertTrue(names.contains("autoboxing_conditional_primitive_both_wrappers"),
                () -> "missing autoboxing_conditional_primitive_both_wrappers");
            assertTrue(names.contains("autoboxing_conditional_reference_unbox"),
                () -> "missing autoboxing_conditional_reference_unbox");
            assertTrue(names.contains("autoboxing_conditional_null_primitive_box_then_null"),
                () -> "missing autoboxing_conditional_null_primitive_box_then_null");
        } finally {
            env.dispose();
        }
    }

    @Test
    void localVariableUnboxing(@TempDir Path dir) throws Exception {
        prove("LocalVariableUnboxing", clazz("LocalVariableUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = a;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void localVariableBoxing(@TempDir Path dir) throws Exception {
        prove("LocalVariableBoxing", clazz("LocalVariableBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    //@ assert a != null;
                    //@ assert a.value == 42;
                }
                """), dir);
    }

    @Test
    void staticVariableAssignmentBoxingAndUnboxing(@TempDir Path dir) throws Exception {
        prove("StaticVariableAssignment", clazz("StaticVariableAssignment", """
                static int unboxTarget;
                static Integer boxTarget;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    unboxTarget = a;
                    boxTarget = 7;
                    //@ assert unboxTarget == 42;
                    //@ assert boxTarget != null;
                }
                """), dir);
    }

    @Test
    void constantNarrowingLocalVariableBoxing(@TempDir Path dir) throws Exception {
        prove("ConstantNarrowingBoxing", clazz("ConstantNarrowingBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = 1;
                    byte x = b;
                    //@ assert x == 1;
                }
                """), dir);
    }

    @Test
    void nullUnboxingSplits(@TempDir Path dir) throws Exception {
        Proof proof = proof("NullUnboxingSplits", clazz("NullUnboxingSplits", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = null;
                    int i = a;
                }
                """), dir);
        assertFalse(proof.closed(), "null unboxing must not silently verify");
        boolean falseGoal = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(falseGoal, () -> "expected the null/false branch, got: " + proof.openGoals());
    }

    @Test
    void ambiguousVarargsOverloadsRemainUnresolved(@TempDir Path dir) throws Exception {
        KeYEnvironment<?> env = environment("AmbiguousVarargs", clazz("AmbiguousVarargs", """
                static int a(int... xs) {
                    return 1;
                }

                static int a(Integer... xs) {
                    return 2;
                }

                static int b(int... xs) {
                    return 3;
                }

                static int b(int x, int... xs) {
                    return 4;
                }

                static int c(long... xs) {
                    return 5;
                }

                static int c(Object... xs) {
                    return 6;
                }
                """), dir);
        try {
            JavaInfo javaInfo = env.getServices().getJavaInfo();
            KeYJavaType cls = javaInfo.getKeYJavaType("AmbiguousVarargs");
            assertNotNull(cls);
            KeYJavaType intType = javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT);
            KeYJavaType integerType = javaInfo.getKeYJavaType("java.lang.Integer");

            assertNull(javaInfo.getProgramMethod(cls, "a", List.of(intType), cls));
            assertNull(javaInfo.getProgramMethod(cls, "b", List.of(intType, intType), cls));
            assertNull(javaInfo.getProgramMethod(cls, "c", List.of(integerType), cls));
        } finally {
            env.dispose();
        }
    }

    @Test
    void wrapperEqualityStaysReferenceEquality(@TempDir Path dir) throws Exception {
        Proof proof = proof("WrapperEqualityReference", clazz("WrapperEqualityReference", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    Integer b = 42;
                    boolean r = a == b;
                    //@ assert r;
                }
                """), dir);
        assertFalse(proof.closed(),
            "wrapper/wrapper equality must stay reference equality, so r is not provable");
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            if (node.getAppliedRuleApp() != null) {
                String rule = node.getAppliedRuleApp().rule().name().toString();
                assertFalse(rule.startsWith("autoboxing_binary_eq"),
                    () -> "mixed equality autoboxing rule must not apply to wrapper/wrapper: "
                        + rule);
                assertFalse(rule.startsWith("autoboxing_binary_ne"),
                    () -> "mixed equality autoboxing rule must not apply to wrapper/wrapper: "
                        + rule);
            }
        }
    }

    @Test
    void noConversionNoRewrite(@TempDir Path dir) throws Exception {
        Proof proof = prove("NoConversionNoRewrite", clazz("NoConversionNoRewrite", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = 1 + 2;
                    //@ assert i == 3;
                }
                """), dir);
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            String text = node.sequent().toString();
            assertFalse(text.contains("valueOf"), () -> "unexpected valueOf in: " + text);
            assertFalse(text.contains(".value"), () -> "unexpected .value in: " + text);
            if (node.getAppliedRuleApp() != null) {
                String rule = node.getAppliedRuleApp().rule().name().toString();
                assertFalse(rule.startsWith("autoboxing"),
                    () -> "unexpected autoboxing rule application: " + rule);
                assertFalse(rule.contains("valueOf"), () -> "unexpected rule: " + rule);
            }
        }
    }

    private static Proof proofToleratingFailure(String className, String source, Path dir)
            throws Exception {
        KeYEnvironment<?> env = environment(className, source, dir);
        try {
            var contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getMethodDeclaration().getName().equals("m"))
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no contract for m"));
            Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            try {
                starter.start();
            } catch (RuntimeException e) {
                // Illegal Java source may fail later in generic rules; only rule applications
                // before that point are relevant here.
            }
            return proof;
        } finally {
            env.dispose();
        }
    }

    private static void assertNoAutoboxingRuleApplied(Proof proof) {
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            if (node.getAppliedRuleApp() != null) {
                String rule = node.getAppliedRuleApp().rule().name().toString();
                assertFalse(rule.startsWith("autoboxing"),
                    () -> "unexpected autoboxing rule application: " + rule);
            }
        }
    }

    @Test
    void illegalCastBoxingIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalCastBoxing", clazz("IllegalCastBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Object o = (Long) 1;
                }
                """), dir);
        assertNoAutoboxingRuleApplied(proof);
    }

    @Test
    void illegalCastUnboxingNarrowingIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalCastUnboxingNarrowing",
            clazz("IllegalCastUnboxingNarrowing", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer a = Integer.valueOf(1);
                        byte b = (byte) a;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof);
    }

    @Test
    void compatiblePrimitiveConditionalAndCastAreNotRewritten(@TempDir Path dir) throws Exception {
        Proof proof =
            prove("CompatibleConditionalAndCast", clazz("CompatibleConditionalAndCast", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        boolean f = true;
                        int a = f ? 1 : 2;
                        int b = (int) a;
                        //@ assert b == 1;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof);
    }

    @Test
    void sameWrapperConditionalKeepsReferenceWithoutConversion(@TempDir Path dir) throws Exception {
        Proof proof = prove("SameWrapperConditionalReference",
            clazz("SameWrapperConditionalReference", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer a = Integer.valueOf(1);
                        Integer b = Integer.valueOf(2);
                        boolean f = true;
                        Integer c = f ? a : b;
                        //@ assert c == a;
                    }
                    """), dir);
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            if (node.getAppliedRuleApp() != null) {
                String rule = node.getAppliedRuleApp().rule().name().toString();
                assertFalse(rule.startsWith("autoboxing_conditional"),
                    () -> "unexpected conditional conversion rule: " + rule);
            }
        }
    }

}
