/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.literal.IntLiteral;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramConstant;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.logic.TermCreationException;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the lazy autoboxing taclets and their assignment rules.
 */
class AutoboxingTacletTest {

    private static Configuration proofSettings;
    private static boolean useJml;

    @BeforeAll
    static void enableJml() {
        proofSettings = ProofSettings.DEFAULT_SETTINGS.asConfiguration();
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(new StrategyProperties());
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofSettings.DEFAULT_SETTINGS.readSettings(proofSettings);
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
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

    private static void assertInvalidConversionRejected(String className, String source, Path dir)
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
            } catch (RuntimeException failure) {
                assertTrue(hasCause(failure, TermCreationException.class),
                    () -> className + " failed for an unexpected reason: " + failure);
            }
            assertFalse(proof.closed(),
                () -> className + " is invalid Java and must not verify");
            assertNoAutoboxingRuleApplied(proof, 1);
        } finally {
            env.dispose();
        }
    }

    private static boolean hasCause(Throwable throwable, Class<? extends Throwable> type) {
        for (Throwable current = throwable; current != null; current = current.getCause()) {
            if (type.isInstance(current)) {
                return true;
            }
        }
        return false;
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
            assertTrue(names.contains("autoboxing_compound_plus_var_wrapper_rhs_primitive"),
                () -> "missing autoboxing_compound_plus_var_wrapper_rhs_primitive");
            assertTrue(names.contains("autoboxing_compound_plus_field_wrapper_rhs_primitive"),
                () -> "missing autoboxing_compound_plus_field_wrapper_rhs_primitive");
            assertTrue(names.contains("autoboxing_postinc_array"),
                () -> "missing autoboxing_postinc_array");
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
    void constantFieldsCarryCompileTimeLiteral(@TempDir Path dir) throws Exception {
        KeYEnvironment<?> env = environment("ConstantFields", clazz("ConstantFields", """
                final int INSTANCE_INT = 5;
                final byte INSTANCE_BYTE = (byte) 3;
                final short INSTANCE_SHORT = 7;
                static final byte STATIC_BYTE = 9;
                """), dir);
        try {
            JavaInfo javaInfo = env.getServices().getJavaInfo();
            KeYJavaType cls = javaInfo.getKeYJavaType("ConstantFields");
            ProgramVariable instanceInt = javaInfo.getAttribute("INSTANCE_INT", cls);
            assertNotNull(instanceInt);
            assertFalse(instanceInt.isStatic());
            assertTrue(instanceInt.getCompileTimeConstant() instanceof IntLiteral);
            assertEquals(5, ((IntLiteral) instanceInt.getCompileTimeConstant()).getValue());

            ProgramVariable instanceByte = javaInfo.getAttribute("INSTANCE_BYTE", cls);
            assertNotNull(instanceByte);
            assertFalse(instanceByte.isStatic());
            assertEquals(3, ((IntLiteral) instanceByte.getCompileTimeConstant()).getValue());

            ProgramVariable instanceShort = javaInfo.getAttribute("INSTANCE_SHORT", cls);
            assertNotNull(instanceShort);
            assertEquals(7, ((IntLiteral) instanceShort.getCompileTimeConstant()).getValue());

            ProgramVariable staticByte = javaInfo.getAttribute("STATIC_BYTE", cls);
            assertNotNull(staticByte);
            assertTrue(staticByte instanceof ProgramConstant);
            assertEquals(9, ((IntLiteral) staticByte.getCompileTimeConstant()).getValue());
        } finally {
            env.dispose();
        }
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
                assertFalse(rule.startsWith("autoboxing_binary_equal"),
                    () -> "mixed equality autoboxing rule must not apply to wrapper/wrapper: "
                        + rule);
                assertFalse(rule.startsWith("autoboxing_binary_not_equal"),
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

    @Test
    void primitiveCompoundAndIncrementAreNotRewritten(@TempDir Path dir) throws Exception {
        Proof proof = prove("PrimitiveCompoundAndIncrement",
            clazz("PrimitiveCompoundAndIncrement", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        int a = 1;
                        int b = a + 1;
                        a += 1;
                        a++;
                        //@ assert b == 2;
                        //@ assert a == 3;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanIncrementIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanIncrement",
            clazz("IllegalBooleanIncrement", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        b++;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanArithmeticCompoundIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanArithmeticCompound",
            clazz("IllegalBooleanArithmeticCompound", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        b += true;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanShiftOperandIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanShiftOperand",
            clazz("IllegalBooleanShiftOperand", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer a = Integer.valueOf(1);
                        a <<= true;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanShiftTargetIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanShiftTarget",
            clazz("IllegalBooleanShiftTarget", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        b <<= 1;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanArithmeticIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanArithmetic",
            clazz("IllegalBooleanArithmetic", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean a = Boolean.valueOf(true);
                        Boolean b = Boolean.valueOf(false);
                        int r = a + b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanRelationalIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanRelational",
            clazz("IllegalBooleanRelational", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean a = Boolean.valueOf(true);
                        Boolean b = Boolean.valueOf(false);
                        boolean r = a < b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalIntegerLogicalOperatorIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalIntegerLogical",
            clazz("IllegalIntegerLogical", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer a = Integer.valueOf(1);
                        Integer b = Integer.valueOf(2);
                        boolean r = a && b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanShiftOperandsAreNotConverted(@TempDir Path dir) throws Exception {
        Proof left = proofToleratingFailure("IllegalBooleanShiftLeft",
            clazz("IllegalBooleanShiftLeft", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean a = Boolean.valueOf(true);
                        int r = a << 1;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(left, 1);

        Proof right = proofToleratingFailure("IllegalBooleanShiftRight",
            clazz("IllegalBooleanShiftRight", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer a = Integer.valueOf(1);
                        Boolean b = Boolean.valueOf(true);
                        int r = a << b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(right, 1);

        Proof primitiveLeft = proofToleratingFailure("IllegalBooleanShiftPrimitiveLeft",
            clazz("IllegalBooleanShiftPrimitiveLeft", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        int r = 1 << b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(primitiveLeft, 1);
    }

    @Test
    void illegalUnaryOperatorsAreNotConverted(@TempDir Path dir) throws Exception {
        Proof minus = proofToleratingFailure("IllegalUnaryMinusBoolean",
            clazz("IllegalUnaryMinusBoolean", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        int r = -b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(minus, 1);

        Proof plus = proofToleratingFailure("IllegalUnaryPlusBoolean",
            clazz("IllegalUnaryPlusBoolean", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        int r = +b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(plus, 1);

        Proof bitnot = proofToleratingFailure("IllegalBitNotDouble",
            clazz("IllegalBitNotDouble", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Double d = Double.valueOf(1.0);
                        long r = ~d;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(bitnot, 1);

        Proof not = proofToleratingFailure("IllegalNotInteger",
            clazz("IllegalNotInteger", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer i = Integer.valueOf(1);
                        boolean r = !i;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(not, 1);
    }

    @Test
    void illegalBitwiseOperatorsAreNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBitwiseDouble",
            clazz("IllegalBitwiseDouble", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Double a = Double.valueOf(1.0);
                        Double b = Double.valueOf(2.0);
                        double r = a & b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalReturnOperatorsAreNotConverted(@TempDir Path dir) throws Exception {
        Proof addition = proofToleratingFailure("IllegalReturnAddition",
            clazz("IllegalReturnAddition", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Boolean a = Boolean.valueOf(true);
                        Boolean b = Boolean.valueOf(false);
                        return a + b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(addition, 1);

        Proof unary = proofToleratingFailure("IllegalReturnUnaryMinus",
            clazz("IllegalReturnUnaryMinus", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Boolean b = Boolean.valueOf(true);
                        return -b;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(unary, 1);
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

    private static void assertNoAutoboxingRuleApplied(Proof proof, int minimumApplied) {
        int applied = 0;
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            if (node.getAppliedRuleApp() != null) {
                applied++;
                String rule = node.getAppliedRuleApp().rule().name().toString();
                assertFalse(rule.startsWith("autoboxing"),
                    () -> "unexpected autoboxing rule application: " + rule);
            }
        }
        final int appliedCount = applied;
        assertTrue(appliedCount >= minimumApplied,
            () -> "proof aborted before reaching the case under test: applied rules="
                + appliedCount);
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
        assertNoAutoboxingRuleApplied(proof, 1);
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
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalCastConstantNarrowingIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalCastConstantNarrowing",
            clazz("IllegalCastConstantNarrowing", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Object o = (Byte) 42;
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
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
        assertNoAutoboxingRuleApplied(proof, 1);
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


    @Test
    void contextConversionRulesApply(@TempDir Path dir) throws Exception {
        Proof proof = prove("ContextConversionRules", clazz("ContextConversionRules", """
                Integer wrapper;
                int primitive;

                static Integer boxedReturn() {
                    return (Integer) 42;
                }

                static int unboxedReturn() {
                    Integer a = Integer.valueOf(42);
                    return (int) a;
                }

                static int conditionalReturn(boolean f) {
                    return f ? 1 : Integer.valueOf(42);
                }

                static int referenceConditionalReturn(boolean f) {
                    Integer a = Integer.valueOf(1);
                    Integer b = Integer.valueOf(2);
                    return f ? a : b;
                }

                static int nullPrimitiveReturn(boolean f) {
                    return f ? null : 1;
                }

                static Integer boxedNullReturn(boolean f) {
                    return f ? null : 1;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    wrapper = (Integer) 42;
                    Integer a = Integer.valueOf(7);
                    primitive = (int) a;
                    Integer[] wrappers = new Integer[4];
                    int[] primitives = new int[4];
                    Integer b = Integer.valueOf(8);
                    wrappers[0] = (Integer) 42;
                    primitives[0] = (int) b;
                    boolean f = false;
                    boolean t = true;
                    wrapper = f ? 1 : Integer.valueOf(42);
                    primitive = t ? a : 0;
                    wrappers[1] = f ? 1 : Integer.valueOf(42);
                    primitives[1] = f ? Integer.valueOf(9) : 0;
                    primitive = t ? a : b;
                    primitives[2] = t ? a : b;
                    primitive = f ? null : 1;
                    primitives[3] = f ? null : 1;
                    wrapper = f ? null : 1;
                    wrappers[2] = f ? null : 1;
                    int r1 = unboxedReturn();
                    Integer r2 = boxedReturn();
                    int r3 = conditionalReturn(false);
                    int r4 = referenceConditionalReturn(true);
                    int r5 = nullPrimitiveReturn(false);
                    Integer r6 = boxedNullReturn(false);
                    //@ assert r1 == 42;
                    //@ assert r2 != null;
                    //@ assert r3 == 42;
                    //@ assert r4 == 1;
                    //@ assert r5 == 1;
                    //@ assert r6 != null;
                }
                """), dir);
        Set<String> applied = new HashSet<>();
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            if (node.getAppliedRuleApp() != null) {
                applied.add(node.getAppliedRuleApp().rule().name().toString());
            }
        }
        for (String expected : List.of(
            "autoboxing_cast_boxing_return",
            "autoboxing_cast_unboxing_simple_return",
            "autoboxing_conditional_primitive_right_wrapper_return",
            "autoboxing_conditional_reference_unbox_return",
            "autoboxing_conditional_null_primitive_box_then_null_return",
            "autoboxing_conditional_null_primitive_unbox_then_null_return",
            "autoboxing_cast_boxing_field",
            "autoboxing_cast_unboxing_simple_field",
            "autoboxing_conditional_primitive_right_wrapper_field",
            "autoboxing_conditional_primitive_left_wrapper_field",
            "autoboxing_conditional_reference_unbox_field",
            "autoboxing_conditional_null_primitive_box_then_null_field",
            "autoboxing_conditional_null_primitive_unbox_then_null_field",
            "autoboxing_cast_boxing_array",
            "autoboxing_cast_unboxing_simple_array",
            "autoboxing_conditional_primitive_right_wrapper_array",
            "autoboxing_conditional_primitive_left_wrapper_array",
            "autoboxing_conditional_reference_unbox_array",
            "autoboxing_conditional_null_primitive_box_then_null_array",
            "autoboxing_conditional_null_primitive_unbox_then_null_array")) {
            assertTrue(applied.contains(expected),
                () -> "missing applied rule " + expected + " in " + applied);
        }
    }

    @Test
    void task8ConversionRulesApply(@TempDir Path dir) throws Exception {
        Proof proof = prove("Task8ConversionRules", clazz("Task8ConversionRules", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer idx = 0;
                    int[] a = new int[] { 1 };
                    int x = a[idx];
                    Integer n = 2;
                    int[] b = new int[n];
                    Integer sel = 1;
                    switch (sel) {
                        case 1: break;
                        default: break;
                    }
                    Boolean flag = true;
                    assert flag;
                    if (flag) {
                        x = b[0];
                    }
                    if (flag) {
                        x = 1;
                    } else {
                        x = 2;
                    }
                    //@ assert x == 1;
                }
                """), dir);
        assertAppliedRulesContain(proof, "autoboxing_array_index_read",
            "autoboxing_array_creation_dimension", "autoboxing_switch_selector",
            "autoboxing_assert_unbox", "autoboxing_if_unbox", "autoboxing_if_else_unbox");
    }

    @Test
    void task8LoopConditionRulesApply(@TempDir Path dir) throws Exception {
        Proof whileProof = proofToleratingFailure("Task8WhileConditionRule",
            clazz("Task8WhileConditionRule", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean z = false;
                        while (z) {
                        }
                    }
                    """), dir);
        assertAppliedRulesContain(whileProof, "autoboxing_while_unbox");

        Proof doProof = proofToleratingFailure("Task8DoWhileConditionRule",
            clazz("Task8DoWhileConditionRule", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean z = false;
                        do {
                        } while (z);
                    }
                    """), dir);
        assertAppliedRulesContain(doProof, "autoboxing_do_while_unbox");

        Proof forProof = proofToleratingFailure("Task8ForConditionRule",
            clazz("Task8ForConditionRule", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean z = false;
                        for (; z; ) {
                        }
                    }
                    """), dir);
        assertAppliedRulesContain(forProof, "autoboxing_for_unbox");

        Proof fullForProof = proofToleratingFailure("Task8FullForConditionRule",
            clazz("Task8FullForConditionRule", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean z = false;
                        for (int j = 0; z; j++) {
                        }
                    }
                    """), dir);
        assertAppliedRulesContain(fullForProof, "autoboxing_for_unbox");
    }

    private static void assertAppliedRulesContain(Proof proof, String... expectedRules) {
        Set<String> applied = new HashSet<>();
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            Node node = it.next();
            if (node.getAppliedRuleApp() != null) {
                applied.add(node.getAppliedRuleApp().rule().name().toString());
            }
        }
        for (String expected : expectedRules) {
            assertTrue(applied.contains(expected),
                () -> "missing applied rule " + expected + " in " + applied);
        }
    }

    @Test
    void shadowedWrapperName(@TempDir Path dir) throws Exception {
        prove("ShadowedWrapperName", clazz("ShadowedWrapperName", """
                static class Integer {
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    java.lang.Integer a = 42;
                    java.lang.Integer b = 1 + 2;
                    a++;
                    int i = a;
                    int j = b;
                    //@ assert i == 43;
                    //@ assert j == 3;
                }
                """), dir);
    }

    @Test
    void longConstantDoesNotBox(@TempDir Path dir) throws Exception {
        assertInvalidConversionRejected("InvalidLongBox", clazz("InvalidLongBox", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Long l = 1;
                }
                """), dir);
    }

    @Test
    void outOfRangeByteConstantDoesNotBox(@TempDir Path dir) throws Exception {
        assertInvalidConversionRejected("InvalidByteRange", clazz("InvalidByteRange", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = 128;
                }
                """), dir);
    }

    @Test
    void negativeCharacterConstantDoesNotBox(@TempDir Path dir) throws Exception {
        assertInvalidConversionRejected("InvalidCharacterRange", clazz("InvalidCharacterRange", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Character c = -1;
                }
                """), dir);
    }

    @Test
    void longLiteralDoesNotNarrowToByte(@TempDir Path dir) throws Exception {
        assertInvalidConversionRejected("InvalidLongLiteral", clazz("InvalidLongLiteral", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = 1L;
                }
                """), dir);
    }

    @Test
    void illegalLongArrayIndexIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalLongArrayIndex",
            clazz("IllegalLongArrayIndex", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Long idx = Long.valueOf(0L);
                        int[] a = new int[] { 1 };
                        int x = a[idx];
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalLongArrayDimensionIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalLongArrayDimension",
            clazz("IllegalLongArrayDimension", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Long n = Long.valueOf(2L);
                        int[] a = new int[n];
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void illegalBooleanSwitchSelectorIsNotConverted(@TempDir Path dir) throws Exception {
        Proof proof = proofToleratingFailure("IllegalBooleanSwitchSelector",
            clazz("IllegalBooleanSwitchSelector", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean b = Boolean.valueOf(true);
                        switch (b) {
                            case 1: break;
                            default: break;
                        }
                    }
                    """), dir);
        assertNoAutoboxingRuleApplied(proof, 1);
    }

    @Test
    void methodContractWrongUnboxedArgumentDoesNotClose(@TempDir Path dir) throws Exception {
        Proof proof = proof("UnboxedArgumentRepro", """
                public class UnboxedArgumentRepro {
                    /*@ public normal_behavior
                      @ ensures \\result == y;
                      @ assignable \\nothing;
                      @*/
                    static int f(int y) { return y; }

                    /*@ public normal_behavior
                      @ requires k != null;
                      @ ensures \\result == k.value + 1;
                      @ assignable \\nothing;
                      @*/
                    public static int m(/*@ nullable @*/ Integer k) { return f(k); }
                }
                """, dir);
        assertFalse(proof.closed(), "wrong contract must not close");
    }

    @Test
    void methodContractUnboxesArgumentValid(@TempDir Path dir) throws Exception {
        prove("UnboxedArgumentValid", """
                public class UnboxedArgumentValid {
                    /*@ public normal_behavior
                      @ ensures \\result == y;
                      @ assignable \\nothing;
                      @*/
                    static int f(int y) { return y; }

                    /*@ public normal_behavior
                      @ requires k != null;
                      @ ensures \\result == k.value;
                      @ assignable \\nothing;
                      @*/
                    public static int m(/*@ nullable @*/ Integer k) { return f(k); }
                }
                """, dir);
    }

    @Test
    void methodContractNullUnboxingArgumentDoesNotClose(@TempDir Path dir) throws Exception {
        Proof proof = proof("NullArgument", """
                public class NullArgument {
                    /*@ public normal_behavior
                      @ ensures \\result == y;
                      @ assignable \\nothing;
                      @*/
                    static int f(int y) { return y; }

                    /*@ public normal_behavior
                      @ ensures true;
                      @ assignable \\nothing;
                      @*/
                    public static int m(/*@ nullable @*/ Integer k) { return f(k); }
                }
                """, dir);
        assertFalse(proof.closed(), "null unboxing argument must not silently verify");
        boolean nullBranch = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(nullBranch, () -> "expected the null/false branch, got: " + proof.openGoals());
    }

    @Test
    void methodContractBoxesArgument(@TempDir Path dir) throws Exception {
        prove("BoxedArgument", """
                public class BoxedArgument {
                    /*@ public normal_behavior
                      @ requires y != null;
                      @ ensures \\result == y.value;
                      @ assignable \\nothing;
                      @*/
                    static int f(Integer y) { return y; }

                    /*@ public normal_behavior
                      @ ensures \\result == 42;
                      @ assignable \\nothing;
                      @*/
                    public static int m() { return f(42); }
                }
                """, dir);
    }

    @Test
    void methodContractUnboxesStatementArgument(@TempDir Path dir) throws Exception {
        prove("UnboxedStatementArgument", """
                public class UnboxedStatementArgument {
                    /*@ public normal_behavior
                      @ requires y > 0;
                      @ ensures true;
                      @ assignable \\nothing;
                      @*/
                    static void f(int y) { }

                    /*@ public normal_behavior
                      @ requires k != null && k.value > 0;
                      @ ensures true;
                      @ assignable \\nothing;
                      @*/
                    public static void m(/*@ nullable @*/ Integer k) { f(k); }
                }
                """, dir);
    }

    @Test
    void methodContractUnboxesWideningArgument(@TempDir Path dir) throws Exception {
        prove("UnboxedWideningArgument", """
                public class UnboxedWideningArgument {
                    /*@ public normal_behavior
                      @ ensures \\result == y;
                      @ assignable \\nothing;
                      @*/
                    static long f(long y) { return y; }

                    /*@ public normal_behavior
                      @ requires k != null;
                      @ ensures \\result == k.value;
                      @ assignable \\nothing;
                      @*/
                    public static long m(/*@ nullable @*/ Integer k) { return f(k); }
                }
                """, dir);
    }

    @Test
    void methodContractUnboxesExplicitStaticArgument(@TempDir Path dir) throws Exception {
        prove("UnboxedExplicitStaticArgument", """
                public class UnboxedExplicitStaticArgument {
                    /*@ public normal_behavior
                      @ ensures \\result == y;
                      @ assignable \\nothing;
                      @*/
                    static int f(int y) { return y; }

                    /*@ public normal_behavior
                      @ requires k != null;
                      @ ensures \\result == k.value;
                      @ assignable \\nothing;
                      @*/
                    public static int m(/*@ nullable @*/ Integer k) {
                        return UnboxedExplicitStaticArgument.f(k);
                    }
                }
                """, dir);
    }

    @Test
    void constructorContractUnboxesArgument(@TempDir Path dir) throws Exception {
        prove("ConstructorUnboxedArgument", """
                public class ConstructorUnboxedArgument {
                    /*@ public normal_behavior
                      @ requires y > 0;
                      @ ensures true;
                      @ assignable \\nothing;
                      @*/
                    public ConstructorUnboxedArgument(int y) { }

                    /*@ public normal_behavior
                      @ requires k != null && k.value > 0;
                      @ ensures true;
                      @ assignable \\nothing;
                      @*/
                    public static void m(/*@ nullable @*/ Integer k) {
                        new ConstructorUnboxedArgument(k);
                    }
                }
                """, dir);
    }

    @Test
    void methodContractUnboxesArgumentInParameterArithmetic(@TempDir Path dir) throws Exception {
        prove("UnboxedParameterArithmetic", """
                public class UnboxedParameterArithmetic {
                    /*@ public normal_behavior
                      @ ensures \\result == y + 1;
                      @ assignable \\nothing;
                      @*/
                    static int f(int y) { return y + 1; }

                    /*@ public normal_behavior
                      @ requires k != null;
                      @ ensures \\result == k.value + 1;
                      @ assignable \\nothing;
                      @*/
                    public static int m(/*@ nullable @*/ Integer k) { return f(k); }
                }
                """, dir);
    }

}
