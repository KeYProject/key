/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * End-to-end proofs for boxing and unboxing in assignment contexts.
 */
class AutoboxingProofTest {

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

    private static Proof proof(String className, String source, String method, Path dir)
            throws Exception {
        return proof(className, source, method, dir, false);
    }

    private static Proof proof(String className, String source, String method, Path dir,
            boolean expandLoops) throws Exception {
        Path sub = Files.createDirectories(dir.resolve(className));
        Path file = sub.resolve(className + ".java");
        Files.writeString(file, source);

        KeYEnvironment<?> env = KeYEnvironment.load(file);
        try {
            var contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getMethodDeclaration().getName().equals(method))
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no contract for " + method));
            Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            if (expandLoops) {
                var properties =
                    proof.getSettings().getStrategySettings().getActiveStrategyProperties();
                properties.setProperty(StrategyProperties.LOOP_OPTIONS_KEY,
                    StrategyProperties.LOOP_SCOPE_EXPAND);
                proof.setActiveStrategy(
                    proof.getActiveStrategyFactory().create(proof, properties));
            }
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();
            return proof;
        } finally {
            env.dispose();
        }
    }

    private static void prove(String className, String source, Path dir) throws Exception {
        prove(className, source, dir, false);
    }

    private static void prove(String className, String source, Path dir, boolean expandLoops)
            throws Exception {
        Proof proof = proof(className, source, "m", dir, expandLoops);
        assertTrue(proof.closed(), () -> "Proof did not close. Open goals: " + proof.openGoals());
    }

    private static String clazz(String className, String body) {
        return """
                public class %s {
                    %s
                }
                """.formatted(className, body);
    }

    @Test
    void localVariable(@TempDir Path dir) throws Exception {
        prove("LocalVariable", clazz("LocalVariable", """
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
    void fieldAssignment(@TempDir Path dir) throws Exception {
        prove("FieldAssignment", clazz("FieldAssignment", """
                Integer f;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    f = 42;
                    int i = f;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void fieldUnboxingRead(@TempDir Path dir) throws Exception {
        prove("FieldUnboxingRead", clazz("FieldUnboxingRead", """
                Integer f;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    f = Integer.valueOf(42);
                    int i = f;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void primitiveFieldWriteFromWrapper(@TempDir Path dir) throws Exception {
        prove("PrimitiveFieldWriteFromWrapper", clazz("PrimitiveFieldWriteFromWrapper", """
                int f;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    Integer x = Integer.valueOf(42);
                    f = x;
                    //@ assert f == 42;
                }
                """), dir);
    }

    @Test
    void fieldUnboxingNullSplits(@TempDir Path dir) throws Exception {
        Proof proof = proof("FieldUnboxingNullSplits", clazz("FieldUnboxingNullSplits", """
                /*@ nullable @*/ Integer f;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    int i = f;
                }
                """), "m", dir);
        assertFalse(proof.closed(), "null field unboxing must not silently verify");
        boolean nullBranch = false;
        for (var it = proof.root().subtreeIterator(); it.hasNext();) {
            String label = it.next().getNodeInfo().getBranchLabel();
            if (label != null && label.contains("Null")) {
                nullBranch = true;
                break;
            }
        }
        assertTrue(nullBranch, () -> "expected a null branch, open goals: " + proof.openGoals());
    }

    @Test
    void staticFieldWrapperReadWrite(@TempDir Path dir) throws Exception {
        prove("StaticFieldWrapperReadWrite", clazz("StaticFieldWrapperReadWrite", """
                static Integer boxed;
                static int primitive;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    boxed = 42;
                    int i = boxed;
                    primitive = boxed;
                    //@ assert i == 42;
                    //@ assert primitive == 42;
                }
                """), dir);
    }

    @Test
    void returnValue(@TempDir Path dir) throws Exception {
        prove("ReturnValue", clazz("ReturnValue", """
                static Integer box() {
                    return 42;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = box();
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void boxesMethodArgument(@TempDir Path dir) throws Exception {
        prove("ArgumentBoxing", clazz("ArgumentBoxing", """
                static int id(Integer x) {
                    return x;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = id(42);
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void unboxesMethodArgument(@TempDir Path dir) throws Exception {
        prove("ArgumentUnboxing", clazz("ArgumentUnboxing", """
                static int id(int x) {
                    return x;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = id(a);
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void boxesVarargsElements(@TempDir Path dir) throws Exception {
        prove("VarargsBoxing", clazz("VarargsBoxing", """
                static int first(Integer... xs) {
                    return xs[0];
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = first(42);
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void overloadSelectionPrefersExactMatch(@TempDir Path dir) throws Exception {
        prove("OverloadExactMatch", clazz("OverloadExactMatch", """
                static int id(int x) {
                    return 1;
                }

                static int id(Integer x) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int primitive = id(42);
                    Integer boxedArg = Integer.valueOf(7);
                    int boxed = id(boxedArg);
                    //@ assert primitive == 1;
                    //@ assert boxed == 2;
                }
                """), dir);
    }

    @Test
    void overloadSelectionPrefersWideningOverBoxing(@TempDir Path dir) throws Exception {
        prove("OverloadWideningOverBoxing", clazz("OverloadWideningOverBoxing", """
                static int id(long x) {
                    return 1;
                }

                static int id(Integer x) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = id(42);
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void constructorBoxesArgument(@TempDir Path dir) throws Exception {
        prove("ConstructorBoxing", clazz("ConstructorBoxing", """
                static class C {
                    int value;

                    C(Integer x) {
                        value = x;
                    }
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    C c = new C(42);
                    //@ assert c.value == 42;
                }
                """), dir);
    }

    @Test
    void unboxesVarargsElements(@TempDir Path dir) throws Exception {
        prove("VarargsUnboxing", clazz("VarargsUnboxing", """
                static int sum(int... xs) {
                    return xs[0] + xs[1];
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(40);
                    Integer b = Integer.valueOf(2);
                    int s = sum(a, b);
                    //@ assert s == 42;
                }
                """), dir);
    }

    @Test
    void unboxingWideningMethodArgument(@TempDir Path dir) throws Exception {
        prove("UnboxingWideningArgument", clazz("UnboxingWideningArgument", """
                static int id(long x) {
                    return (int) x;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    int i = id(a);
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void boxingReferenceWideningMethodArgument(@TempDir Path dir) throws Exception {
        prove("BoxingReferenceWideningArgument", clazz("BoxingReferenceWideningArgument", """
                static Object id(Object x) {
                    return x;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Object o = id(42);
                    //@ assert o != null;
                }
                """), dir);
    }

    @Test
    void overloadSelectionPrefersReferenceWideningOverUnboxingWidening(@TempDir Path dir)
            throws Exception {
        prove("OverloadReferenceWideningOverUnboxing",
            clazz("OverloadReferenceWideningOverUnboxing", """
                    static int id(Object x) {
                        return 1;
                    }

                    static int id(long x) {
                        return 2;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer a = Integer.valueOf(42);
                        int i = id(a);
                        //@ assert i == 1;
                    }
                    """), dir);
    }

    @Test
    void overloadSelectionPrefersFixedArityUnboxingOverVarargs(@TempDir Path dir) throws Exception {
        prove("OverloadFixedArityOverVarargs", clazz("OverloadFixedArityOverVarargs", """
                static int id(int x) {
                    return 1;
                }

                static int id(int... xs) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    int i = id(a);
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void constructorUnboxesWidening(@TempDir Path dir) throws Exception {
        prove("ConstructorUnboxingWidening", clazz("ConstructorUnboxingWidening", """
                static class C {
                    long stored;

                    C(long x) {
                        stored = x;
                    }
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    C c = new C(a);
                    //@ assert c.stored == 42L;
                }
                """), dir);
    }

    @Test
    void unboxesVarargsElementsWithWidening(@TempDir Path dir) throws Exception {
        prove("VarargsUnboxingWidening", clazz("VarargsUnboxingWidening", """
                static int sum(long... xs) {
                    return (int) (xs[0] + xs[1]);
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(40);
                    Integer b = Integer.valueOf(2);
                    int s = sum(a, b);
                    //@ assert s == 42;
                }
                """), dir);
    }

    @Test
    void genericSiblingDoesNotBlockConcreteBoxingOverload(@TempDir Path dir) throws Exception {
        prove("GenericSiblingBoxing", clazz("GenericSiblingBoxing", """
                static <T> int id(Object x) {
                    return 1;
                }

                static int id(Integer x) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = id(42);
                    //@ assert i == 2;
                }
                """), dir);
    }

    @Test
    void overloadSelectionPrefersBoxingOverVarargs(@TempDir Path dir) throws Exception {
        prove("OverloadBoxingOverVarargs", clazz("OverloadBoxingOverVarargs", """
                static int id(Object x) {
                    return 1;
                }

                static int id(int... xs) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int i = id(42);
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void overloadSelectionPrefersMoreSpecificVarargs(@TempDir Path dir) throws Exception {
        prove("OverloadVarargsSpecificity", clazz("OverloadVarargsSpecificity", """
                static int id(long... xs) {
                    return 1;
                }

                static int id(double... xs) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    int i = id(a);
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void overloadSelectionPrefersFixedArityUnboxingWideningOverVarargs(@TempDir Path dir)
            throws Exception {
        prove("OverloadFixedUnboxingOverVarargs", clazz("OverloadFixedUnboxingOverVarargs", """
                static int id(long x) {
                    return 1;
                }

                static int id(long... xs) {
                    return 2;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    int i = id(a);
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void constructorBoxesVarargsArgument(@TempDir Path dir) throws Exception {
        prove("ConstructorVarargsBoxing", clazz("ConstructorVarargsBoxing", """
                static class C {
                    int value;

                    C(Integer... xs) {
                        value = xs[0];
                    }
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    C c = new C(42);
                    //@ assert c.value == 42;
                }
                """), dir);
    }

    @Test
    void constructorNormalFormBoxesExplicitConstructorArgument(@TempDir Path dir)
            throws Exception {
        prove("ConstructorNormalFormBoxing", clazz("ConstructorNormalFormBoxing", """
                static class C {
                    int value;

                    C(Integer x) {
                        value = x;
                    }

                    C() {
                        this(42);
                    }
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    C c = new C();
                    //@ assert c.value == 42;
                }
                """), dir);
    }

    @Test
    void arithmeticPromotion(@TempDir Path dir) throws Exception {
        prove("ArithmeticPromotion", clazz("ArithmeticPromotion", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = a + 1;
                    //@ assert i == 43;
                }
                """), dir);
    }

    @Test
    void mixedLongPromotion(@TempDir Path dir) throws Exception {
        prove("MixedLongPromotion", clazz("MixedLongPromotion", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    long v = a + 1L;
                    //@ assert v == 43L;
                }
                """), dir);
    }

    @Test
    void shiftPromotion(@TempDir Path dir) throws Exception {
        prove("ShiftPromotion", clazz("ShiftPromotion", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    long v = a << 2;
                    //@ assert v == 168L;
                }
                """), dir);
    }

    @Test
    void bothWrappedArithmeticPromotion(@TempDir Path dir) throws Exception {
        prove("BothWrappedArithmeticPromotion", clazz("BothWrappedArithmeticPromotion", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    Integer b = 8;
                    int i = a + b;
                    //@ assert i == 50;
                    Long wide = 1L;
                    long v = a + wide;
                    //@ assert v == 43L;
                }
                """), dir);
    }

    @Test
    void unaryOperators(@TempDir Path dir) throws Exception {
        prove("UnaryOperators", clazz("UnaryOperators", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int neg = -a;
                    //@ assert neg == -42;
                    int plus = +a;
                    //@ assert plus == 42;
                    int inv = ~a;
                    //@ assert inv == -43;
                    Boolean t = Boolean.valueOf(true);
                    boolean not = !t;
                    //@ assert !not;
                }
                """), dir);
    }

    @Test
    void booleanOperandsOfOr(@TempDir Path dir) throws Exception {
        prove("BooleanOr", clazz("BooleanOr", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean b = Boolean.valueOf(false);
                    boolean c = false;
                    boolean r = b | c;
                    //@ assert !r;
                }
                """), dir);
    }

    @Test
    void boxedBooleanResult(@TempDir Path dir) throws Exception {
        prove("BoxedBooleanResult", clazz("BoxedBooleanResult", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean b = Boolean.valueOf(true);
                    Boolean c = Boolean.valueOf(false);
                    Boolean r = b & c;
                    boolean out = r;
                    //@ assert !out;
                }
                """), dir);
    }

    @Test
    void boxedArithmeticResult(@TempDir Path dir) throws Exception {
        prove("BoxedArithmeticResult", clazz("BoxedArithmeticResult", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    Integer r = a + 1;
                    //@ assert r != null;
                    //@ assert r.value == 43;
                }
                """), dir);
    }

    @Test
    void comparisonAndLogicalOperators(@TempDir Path dir) throws Exception {
        prove("ComparisonAndLogicalOperators", clazz("ComparisonAndLogicalOperators", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 2;
                    long b = 3L;
                    boolean lt = a < b;
                    //@ assert lt;
                    boolean ge = a >= b;
                    //@ assert !ge;
                    boolean ne = a != 2;
                    //@ assert !ne;
                    Boolean t = Boolean.valueOf(true);
                    Boolean f = Boolean.valueOf(false);
                    boolean and = t && !f;
                    //@ assert and;
                }
                """), dir);
    }

    @Test
    void returnBinaryOperator(@TempDir Path dir) throws Exception {
        prove("ReturnBinaryOperator", clazz("ReturnBinaryOperator", """
                /*@ normal_behavior
                  @ ensures \\result == 43;
                  @*/
                public static int m() {
                    Integer a = 42;
                    return a + 1;
                }
                """), dir);
    }

    @Test
    void booleanCondition(@TempDir Path dir) throws Exception {
        prove("BooleanCondition", clazz("BooleanCondition", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean z = true;
                    int i = 0;
                    if (z) {
                        i = 1;
                    }
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void arrayIndex(@TempDir Path dir) throws Exception {
        prove("ArrayIndex", clazz("ArrayIndex", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer idx = 1;
                    int[] values = new int[] { 5, 6, 7 };
                    int x = values[idx];
                    //@ assert x == 6;
                }
                """), dir);
    }

    @Test
    void switchSelector(@TempDir Path dir) throws Exception {
        prove("SwitchSelector", clazz("SwitchSelector", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 2;
                    int r = 0;
                    switch (a) {
                        case 1: r = 1; break;
                        case 2: r = 2; break;
                        default: r = 0; break;
                    }
                    //@ assert r == 2;
                }
                """), dir);
    }

    @Test
    void compoundAssignment(@TempDir Path dir) throws Exception {
        prove("CompoundAssignment", clazz("CompoundAssignment", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    a += 1;
                    int i = a;
                    //@ assert i == 43;
                }
                """), dir);
    }

    @Test
    void postIncrement(@TempDir Path dir) throws Exception {
        prove("PostIncrement", clazz("PostIncrement", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = a++;
                    int j = a;
                    //@ assert i == 42;
                    //@ assert j == 43;
                }
                """), dir);
    }

    @Test
    void preIncrement(@TempDir Path dir) throws Exception {
        prove("PreIncrement", clazz("PreIncrement", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = ++a;
                    //@ assert i == 43;
                }
                """), dir);
    }

    @Test
    void incrementInBinaryExpression(@TempDir Path dir) throws Exception {
        prove("IncrementBinary", clazz("IncrementBinary", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = a++ + a++;
                    int j = a;
                    //@ assert i == 85;
                    //@ assert j == 44;
                }
                """), dir);
    }

    @Test
    void incrementInCall(@TempDir Path dir) throws Exception {
        prove("IncrementCall", clazz("IncrementCall", """
                static int id(int x) {
                    return x;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = id(a++);
                    int j = a;
                    //@ assert i == 42;
                    //@ assert j == 43;
                }
                """), dir);
    }

    @Test
    void castBoxing(@TempDir Path dir) throws Exception {
        prove("CastBoxing", clazz("CastBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = (Integer) 42;
                    int i = a;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void castUnboxing(@TempDir Path dir) throws Exception {
        prove("CastUnboxing", clazz("CastUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    int i = (int) a;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void castToObject(@TempDir Path dir) throws Exception {
        prove("CastToObject", clazz("CastToObject", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Object o = (Object) 42;
                    //@ assert o != null;
                }
                """), dir);
    }

    @Test
    void assignmentToNumber(@TempDir Path dir) throws Exception {
        prove("AssignmentToNumber", clazz("AssignmentToNumber", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Number n = 42;
                    //@ assert n != null;
                }
                """), dir);
    }

    @Test
    void numericConditional(@TempDir Path dir) throws Exception {
        prove("NumericConditional", clazz("NumericConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    boolean f = true;
                    int i = f ? a : 0;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void conditionalBoxing(@TempDir Path dir) throws Exception {
        prove("ConditionalBoxing", clazz("ConditionalBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    boolean f = false;
                    Integer a = f ? 1 : Integer.valueOf(42);
                    int i = a;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void primitiveAndStringConditional(@TempDir Path dir) throws Exception {
        prove("PrimitiveStringConditional", clazz("PrimitiveStringConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    boolean f = false;
                    Object o = f ? 42 : "s";
                    //@ assert o != null;
                }
                """), dir);
    }

    @Test
    void arrayInitializer(@TempDir Path dir) throws Exception {
        prove("ArrayInitializer", clazz("ArrayInitializer", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] xs = { 1, 2 };
                    int i = xs[1];
                    //@ assert i == 2;
                }
                """), dir);
    }

    @Test
    void arrayStoreAndRead(@TempDir Path dir) throws Exception {
        prove("ArrayStoreAndRead", clazz("ArrayStoreAndRead", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] xs = new Integer[2];
                    xs[0] = 42;
                    int i = xs[0];
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void primitiveArrayStoreFromBoxed(@TempDir Path dir) throws Exception {
        prove("PrimitiveArrayStore", clazz("PrimitiveArrayStore", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = new int[1];
                    Integer x = 42;
                    a[0] = x;
                    //@ assert a[0] == 42;
                }
                """), dir);
    }

    @Test
    void arrayReadBoxing(@TempDir Path dir) throws Exception {
        prove("ArrayReadBoxing", clazz("ArrayReadBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = new int[1];
                    a[0] = 42;
                    Integer i = a[0];
                    //@ assert i != null && i.value == 42;
                }
                """), dir);
    }

    @Test
    void arrayIndexEvaluationOrder(@TempDir Path dir) throws Exception {
        prove("ArrayIndexEvaluationOrder", clazz("ArrayIndexEvaluationOrder", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] a = new Integer[2];
                    int storeIdx = 0;
                    a[storeIdx++] = 42;
                    //@ assert storeIdx == 1;
                    int readIdx = 0;
                    int i = a[readIdx++];
                    //@ assert readIdx == 1;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void enhancedForBoxing(@TempDir Path dir) throws Exception {
        prove("EnhancedForBoxing", clazz("EnhancedForBoxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = { 1, 2, 3 };
                    int s = 0;
                    for (Integer x : a) {
                        s += x;
                    }
                    //@ assert s == 6;
                }
                """), dir, true);
    }

    @Test
    void enhancedForUnboxing(@TempDir Path dir) throws Exception {
        prove("EnhancedForUnboxing", clazz("EnhancedForUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] a = { 1, 2, 3 };
                    int s = 0;
                    for (int x : a) {
                        s += x;
                    }
                    //@ assert s == 6;
                }
                """), dir, true);
    }

    @Test
    void unboxingWithLoopInvariantLoads(@TempDir Path dir) throws Exception {
        Path sub = Files.createDirectories(dir.resolve("UnboxingWithInvariant"));
        Path file = sub.resolve("UnboxingWithInvariant.java");
        Files.writeString(file, clazz("UnboxingWithInvariant", """
                /*@ public normal_behavior
                  @ requires (\\forall int j; 0 <= j && j < a.length; a[j] != null);
                  @ ensures true;
                  @*/
                public int sum(Integer[] a) {
                    int n = 0;
                    /*@ loop_invariant true; assignable n; @*/
                    for (int x : a) {
                        n += x;
                    }
                    return n;
                }
                """));
        KeYEnvironment<?> env = KeYEnvironment.load(file);
        try {
            assertTrue(env.getProofContracts().stream()
                    .anyMatch(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getMethodDeclaration().getName().equals("sum")));
        } finally {
            env.dispose();
        }
    }

    private record WrapperCase(String name, String primitive, String wrapper, String literal,
            String assignmentAssertion, String argumentAssertion) {
    }

    private static final java.util.List<WrapperCase> WRAPPERS = java.util.List.of(
        new WrapperCase("Boolean", "boolean", "Boolean", "true", "i", "j"),
        new WrapperCase("Byte", "byte", "Byte", "(byte) 42", "i == 42", "j == 42"),
        new WrapperCase("Short", "short", "Short", "(short) 42", "i == 42", "j == 42"),
        new WrapperCase("Character", "char", "Character", "'x'", "i == 'x'", "j == 'x'"),
        new WrapperCase("Integer", "int", "Integer", "42", "i == 42", "j == 42"),
        new WrapperCase("Long", "long", "Long", "42L", "i == 42L", "j == 42L"),
        new WrapperCase("Float", "float", "Float", "1.5f", "a != null", "b != null"),
        new WrapperCase("Double", "double", "Double", "1.5d", "a != null", "b != null"));

    @Test
    void allWrapperTypes(@TempDir Path dir) throws Exception {
        for (WrapperCase c : WRAPPERS) {
            String source = clazz(c.name() + "Assignment", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        %s a = %s;
                        %s i = a;
                        //@ assert %s;
                    }
                    """.formatted(c.wrapper(), c.literal(), c.primitive(),
                c.assignmentAssertion()));
            prove(c.name() + "Assignment", source, dir);
        }
    }

    @Test
    void allWrapperArguments(@TempDir Path dir) throws Exception {
        for (WrapperCase c : WRAPPERS) {
            String source = clazz(c.name() + "Arguments", """
                    static %s id(%s x) {
                        return x;
                    }

                    static %s wid(%s x) {
                        return x;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        %s i = id(%s.valueOf(%s));
                        %s b = wid(%s);
                        %s j = b;
                        //@ assert %s;
                    }
                    """.formatted(c.primitive(), c.primitive(), c.wrapper(), c.wrapper(),
                c.primitive(), c.wrapper(), c.literal(), c.wrapper(), c.literal(), c.primitive(),
                c.argumentAssertion()));
            prove(c.name() + "Arguments", source, dir);
        }
    }

    @Test
    void bothBoxedConditionalKeepsReferenceIdentity(@TempDir Path dir) throws Exception {
        prove("BothBoxedConditional", clazz("BothBoxedConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(1);
                    Integer b = Integer.valueOf(42);
                    boolean f = false;
                    Integer c = f ? a : b;
                    //@ assert c == b;
                }
                """), dir);
    }

    @Test
    void unboxesBothBoxedConditionalToPrimitive(@TempDir Path dir) throws Exception {
        prove("BothBoxedToPrimitive", clazz("BothBoxedToPrimitive", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(1);
                    Integer b = Integer.valueOf(2);
                    boolean f = true;
                    int i = f ? a : b;
                    //@ assert i == 1;
                }
                """), dir);
    }

    @Test
    void bothBoxedConditionalSelectsNull(@TempDir Path dir) throws Exception {
        prove("NullConditionalBranch", clazz("NullConditionalBranch", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = null;
                    Integer b = Integer.valueOf(42);
                    boolean f = true;
                    Integer c = f ? a : b;
                    //@ assert c == null;
                }
                """), dir);
    }

    @Test
    void bothBoxedBooleanConditionalKeepsReferenceIdentity(@TempDir Path dir) throws Exception {
        prove("BoxedBooleanConditional", clazz("BoxedBooleanConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean a = Boolean.valueOf(true);
                    Boolean b = Boolean.valueOf(false);
                    boolean f = false;
                    Boolean c = f ? a : b;
                    //@ assert c == b;
                }
                """), dir);
    }

    @Test
    void boxesBooleanConditionalBranch(@TempDir Path dir) throws Exception {
        prove("BooleanConditionalBranch", clazz("BooleanConditionalBranch", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean a = Boolean.valueOf(true);
                    boolean f = true;
                    Boolean c = f ? a : false;
                    boolean r = c;
                    //@ assert r;
                }
                """), dir);
    }

    @Test
    void booleanOperandsOfAnd(@TempDir Path dir) throws Exception {
        prove("BooleanAnd", clazz("BooleanAnd", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean b = Boolean.valueOf(true);
                    boolean c = true;
                    boolean r = b & c;
                    //@ assert r;
                }
                """), dir);
    }

    @Test
    void booleanEqualityWithPrimitive(@TempDir Path dir) throws Exception {
        prove("BooleanEquality", clazz("BooleanEquality", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean b = Boolean.valueOf(true);
                    boolean r = b == true;
                    //@ assert r;
                }
                """), dir);
    }

    @Test
    void booleanCompoundAssignment(@TempDir Path dir) throws Exception {
        prove("BooleanCompound", clazz("BooleanCompound", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean b = Boolean.valueOf(true);
                    b &= true;
                    boolean r = b;
                    //@ assert r;
                }
                """), dir);
    }

    @Test
    void boxesNarrowedConstants(@TempDir Path dir) throws Exception {
        prove("NarrowedConstants", clazz("NarrowedConstants", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Character c = 65;
                    char ch = c;
                    //@ assert ch == 65;
                    Byte b = (short) 1;
                    byte bb = b;
                    //@ assert bb == 1;
                    Short s = (byte) 2;
                    short ss = s;
                    //@ assert ss == 2;
                    Byte min = -128;
                    byte minByte = min;
                    //@ assert minByte == -128;
                    Character max = 65535;
                    char maxChar = max;
                    //@ assert maxChar == 65535;
                    Short minShort = -32768;
                    short minShortValue = minShort;
                    //@ assert minShortValue == -32768;
                    Character letter = 'a';
                    char letterChar = letter;
                    //@ assert letterChar == 'a';
                }
                """), dir);
    }

    @Test
    void narrowsCompoundAssignmentAndConstantExpression(@TempDir Path dir) throws Exception {
        prove("ByteCompound", clazz("ByteCompound", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = 1 + 2;
                    byte x = b;
                    //@ assert x == 3;
                    b += 1;
                    byte y = b;
                    //@ assert y == 4;
                    Short s = (short) 7;
                    s -= 2;
                    short z = s;
                    //@ assert z == 5;
                }
                """), dir);
    }

    @Test
    void arrayElementIncrement(@TempDir Path dir) throws Exception {
        prove("ArrayElementIncrement", clazz("ArrayElementIncrement", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures \\result == 6;
                  @*/
                public static int m() {
                    Integer[] arr = new Integer[] { Integer.valueOf(5) };
                    arr[0]++;
                    return arr[0];
                }
                """), dir);
    }

    @Test
    void constantVariableNarrowing(@TempDir Path dir) throws Exception {
        prove("ConstantVariable", clazz("ConstantVariable", """
                static final int FIELD_K = 5;

                /*@ normal_behavior
                  @ ensures \\result.value == 5;
                  @*/
                public static Byte m() {
                    final int K = 5;
                    Byte r = K;
                    final int SUM = 1 + 2;
                    Byte s = SUM;
                    Byte computed = K + SUM;
                    Byte field = FIELD_K;
                    byte computedValue = computed;
                    byte fieldValue = field;
                    //@ assert computedValue == 8;
                    //@ assert fieldValue == 5;
                    return r;
                }
                """), dir);
    }

    @Test
    void finalInstanceFieldConstantVariableNarrowing(@TempDir Path dir) throws Exception {
        prove("InstanceConstantVariable", clazz("InstanceConstantVariable", """
                final int INSTANCE_K = 5;
                final short INSTANCE_SHORT = 7;
                final byte INSTANCE_BYTE = (byte) 3;

                /*@ normal_behavior
                  @ ensures \\result != null;
                  @*/
                public Byte m() {
                    Byte r = INSTANCE_K;
                    Short s = INSTANCE_SHORT;
                    Byte b = INSTANCE_BYTE;
                    //@ assert r != null && s != null && b != null;
                    return r;
                }
                """), dir);
    }

    @Test
    void bitwiseComplement(@TempDir Path dir) throws Exception {
        prove("BitwiseComplement", clazz("BitwiseComplement", """
                /*@ normal_behavior
                  @ requires a.value == 0;
                  @ ensures \\result == -1;
                  @*/
                public static int m(Integer a) {
                    return ~a;
                }
                """), dir);
    }

    @Test
    void forUpdateIncrement(@TempDir Path dir) throws Exception {
        prove("ForUpdate", clazz("ForUpdate", """
                /*@ normal_behavior
                  @ ensures \\result == 3;
                  @*/
                public static int m() {
                    int s = 0;
                    for (Integer i = 0; i < 3; i++) {
                        s++;
                    }
                    return s;
                }
                """), dir, true);
    }

    @Test
    void forInitIncrement(@TempDir Path dir) throws Exception {
        prove("ForInitIncrement", clazz("ForInitIncrement", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures \\result == 2;
                  @*/
                public static int m() {
                    int s = 0;
                    Integer i = 0;
                    for (i++; i < 3; i++) {
                        s++;
                    }
                    return s;
                }
                """), dir, true);
    }

    @Test
    void arrayElementIncrementEvaluatesIndexOnce(@TempDir Path dir) throws Exception {
        prove("ArrayElementIncrementIndexOnce", clazz("ArrayElementIncrementIndexOnce", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] arr = new Integer[] { 1, 2 };
                    int i = 0;
                    arr[i++]++;
                    int first = arr[0];
                    int second = arr[1];
                    //@ assert i == 1;
                    //@ assert first == 2;
                    //@ assert second == 2;
                    i = 0;
                    arr[i++] += 1;
                    int third = arr[0];
                    //@ assert i == 1;
                    //@ assert third == 3;
                    //@ assert second == 2;
                }
                """), dir);
    }

    @Test
    void compoundAndIncrementUsedAsValues(@TempDir Path dir) throws Exception {
        prove("CompoundAndIncrementUsedValues", clazz("CompoundAndIncrementUsedValues", """
                Integer f;
                int primitiveField;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    f = 1;
                    int raised = (f += 1);
                    Integer old = f++;
                    int oldValue = old;
                    int[] arr = new int[] { 1 };
                    Integer one = 1;
                    int stored = (arr[0] += one);
                    primitiveField = 1;
                    primitiveField += one;
                    boolean flag = true;
                    Boolean boxedFalse = false;
                    flag &= boxedFalse;
                    //@ assert raised == 2;
                    //@ assert oldValue == 2;
                    //@ assert stored == 2;
                    //@ assert arr[0] == 2;
                    //@ assert primitiveField == 2;
                    //@ assert !flag;
                }
                """), dir);
    }

    @Test
    void fieldCompoundAssignmentAndIncrement(@TempDir Path dir) throws Exception {
        prove("FieldCompoundAndIncrement", clazz("FieldCompoundAndIncrement", """
                Integer f;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    f = 1;
                    f += 1;
                    f++;
                    int i = ++f;
                    int j = f;
                    //@ assert i == 4;
                    //@ assert j == 4;
                }
                """), dir);
    }

    @Test
    void compoundAssignmentWithBoxedRightOperand(@TempDir Path dir) throws Exception {
        prove("CompoundBoxedRight", clazz("CompoundBoxedRight", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int s = 1;
                    Integer x = 41;
                    s += x;
                    //@ assert s == 42;
                }
                """), dir);
    }

    @Test
    void compoundAssignmentUsedAsValue(@TempDir Path dir) throws Exception {
        prove("CompoundUsedAsValue", clazz("CompoundUsedAsValue", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    int i = (a += 1);
                    int j = a;
                    //@ assert i == 43;
                    //@ assert j == 43;
                }
                """), dir);
    }

    @Test
    void byteCompoundAssignmentNarrows(@TempDir Path dir) throws Exception {
        prove("ByteCompoundNarrows", clazz("ByteCompoundNarrows", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = (byte) 1;
                    b += 1;
                    byte y = b;
                    //@ assert y == 2;
                }
                """), dir);
    }

    @Test
    void postIncrementKeepsOldReference(@TempDir Path dir) throws Exception {
        prove("PostIncrementOldReference", clazz("PostIncrementOldReference", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 42;
                    Integer old = a++;
                    int oldValue = old;
                    int newValue = a;
                    //@ assert oldValue == 42;
                    //@ assert newValue == 43;
                }
                """), dir);
    }

    @Test
    void staticFieldCompoundAssignment(@TempDir Path dir) throws Exception {
        prove("StaticFieldCompound", clazz("StaticFieldCompound", """
                static Integer s;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    s = 1;
                    s += 1;
                    int i = s;
                    //@ assert i == 2;
                }
                """), dir);
    }

    @Test
    void shiftCompoundAssignment(@TempDir Path dir) throws Exception {
        prove("ShiftCompound", clazz("ShiftCompound", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 1;
                    a <<= 3;
                    int shiftedLeft = a;
                    Integer b = 16;
                    b >>= 2;
                    int shiftedRight = b;
                    Long wide = 16L;
                    wide >>= 2;
                    long wideShifted = wide;
                    Integer d = 1;
                    Integer bits = 2;
                    d <<= bits;
                    int shiftedByWrapper = d;
                    int e = 1;
                    Integer distance = 3;
                    e <<= distance;
                    //@ assert shiftedLeft == 8;
                    //@ assert shiftedRight == 4;
                    //@ assert wideShifted == 4L;
                    //@ assert shiftedByWrapper == 4;
                    //@ assert e == 8;
                }
                """), dir);
    }

    @Test
    void unsignedShiftCompoundAssignment(@TempDir Path dir) throws Exception {
        prove("UnsignedShiftCompound", clazz("UnsignedShiftCompound", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer c = 8;
                    c >>>= 1;
                    //@ assert c != null;
                }
                """), dir);
    }

    @Test
    void divisionAndModuloCompoundNarrowing(@TempDir Path dir) throws Exception {
        prove("DivisionModuloCompound", clazz("DivisionModuloCompound", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = (byte) 100;
                    b /= 7;
                    byte quotient = b;
                    Short s = (short) 100;
                    s %= 7;
                    short remainder = s;
                    //@ assert quotient == 14;
                    //@ assert remainder == 2;
                }
                """), dir);
    }

    @Test
    void bitwiseCompoundAssignment(@TempDir Path dir) throws Exception {
        prove("BitwiseCompound", clazz("BitwiseCompound", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 6;
                    a &= 3;
                    int and = a;
                    a |= 8;
                    int or = a;
                    a ^= 1;
                    int xor = a;
                    Integer mask = 3;
                    Integer b = 5;
                    b |= mask;
                    int wrapperOr = b;
                    b ^= mask;
                    int wrapperXor = b;
                    b &= mask;
                    int wrapperAnd = b;
                    Byte c = (byte) 6;
                    c |= 1;
                    byte byteOr = c;
                    Boolean flag = true;
                    Boolean no = false;
                    flag &= no;
                    boolean flagAnd = flag;
                    flag |= true;
                    boolean flagOr = flag;
                    flag ^= Boolean.valueOf(true);
                    boolean flagXor = flag;
                    //@ assert and == 2;
                    //@ assert or == 10;
                    //@ assert xor == 11;
                    //@ assert wrapperOr == 7;
                    //@ assert wrapperXor == 4;
                    //@ assert wrapperAnd == 0;
                    //@ assert byteOr == 7;
                    //@ assert !flagAnd;
                    //@ assert flagOr;
                    //@ assert !flagXor;
                }
                """), dir);
    }

    @Test
    void wrapperCompoundAssignmentCombinations(@TempDir Path dir) throws Exception {
        prove("WrapperCompoundCombinations", clazz("WrapperCompoundCombinations", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = 10;
                    Integer b = 3;
                    a += b;
                    a -= b;
                    a *= b;
                    a /= b;
                    a %= b;
                    int result = a;
                    Byte p = (byte) 10;
                    Byte q = (byte) 3;
                    p += q;
                    p -= q;
                    p *= q;
                    p /= q;
                    p %= q;
                    byte byteResult = p;
                    //@ assert result == 1;
                    //@ assert byteResult == 1;
                }
                """), dir);
    }

    @Test
    void nullUnboxingSplits(@TempDir Path dir) throws Exception {
        Proof proof = proof("NullUnboxing", clazz("NullUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = null;
                    int i = a;
                }
                """), "m", dir);
        assertFalse(proof.closed(), "null unboxing must not silently verify");
        boolean falseGoal = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(falseGoal, () -> "expected the null/false branch, got: " + proof.openGoals());
    }

    @Test
    void charConditional(@TempDir Path dir) throws Exception {
        prove("CharConditional", clazz("CharConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    char x = 'a';
                    char y = 'b';
                    boolean f = true;
                    char c = f ? x : y;
                    //@ assert c == 'a';
                }
                """), dir);
    }

    @Test
    void boxedByteAndShortConditional(@TempDir Path dir) throws Exception {
        prove("ByteShortConditional", clazz("ByteShortConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte x = Byte.valueOf((byte) 1);
                    Short y = Short.valueOf((short) 2);
                    boolean f = true;
                    short s = f ? x : y;
                    //@ assert s == 1;
                }
                """), dir);
    }

    @Test
    void boxedIntegerAndLongConditional(@TempDir Path dir) throws Exception {
        prove("IntegerLongConditional", clazz("IntegerLongConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer x = Integer.valueOf(1);
                    Long y = Long.valueOf(2L);
                    boolean f = false;
                    long v = f ? x : y;
                    //@ assert v == 2L;
                }
                """), dir);
    }

    @Test
    void constantNarrowingConditional(@TempDir Path dir) throws Exception {
        prove("ConstantNarrowingConditional", clazz("ConstantNarrowingConditional", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    byte b = 2;
                    boolean f = true;
                    byte narrowed = f ? b : 2;
                    //@ assert narrowed == 2;
                    char c = f ? 'A' : 65;
                    //@ assert c == 65;
                }
                """), dir);
    }

    @Test
    void nullConditionalInOperator(@TempDir Path dir) throws Exception {
        prove("NullConditionalOperator", clazz("NullConditionalOperator", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    boolean f = false;
                    int i = (f ? null : 1) + 1;
                    //@ assert i == 2;
                }
                """), dir);
    }

    @Test
    void nullBooleanConditionalInOperator(@TempDir Path dir) throws Exception {
        prove("NullBooleanConditionalOperator", clazz("NullBooleanConditionalOperator", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    boolean f = false;
                    Boolean b = (f ? null : true) & false;
                    boolean r = b;
                    //@ assert !r;
                }
                """), dir);
    }

    @Test
    void nullConditionalInOperatorSplits(@TempDir Path dir) throws Exception {
        Proof proof =
            proof("NullConditionalOperatorSplit", clazz("NullConditionalOperatorSplit", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        boolean f = true;
                        int i = (f ? null : 1) + 1;
                    }
                    """), "m", dir);
        assertFalse(proof.closed(), "the null branch of the conditional must split");
        boolean falseGoal = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(falseGoal, () -> "expected the null/false branch, got: " + proof.openGoals());
    }

    @Test
    void mixedWrapperConditionalBoxesToLong(@TempDir Path dir) throws Exception {
        prove("MixedWrapperConditionalLong", clazz("MixedWrapperConditionalLong", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer x = Integer.valueOf(1);
                    Long y = Long.valueOf(2L);
                    boolean f = true;
                    Object o = f ? x : y;
                    //@ assert o instanceof java.lang.Long;
                    Long l = (Long) o;
                    long v = l;
                    //@ assert v == 1L;
                }
                """), dir);
    }

    @Test
    void nullPrimitiveConditionalAssignedToPrimitive(@TempDir Path dir) throws Exception {
        prove("NullPrimitiveConditionalAssignment", clazz("NullPrimitiveConditionalAssignment", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    boolean t = true;
                    boolean f = false;
                    int a = f ? null : 1;
                    int b = t ? 2 : null;
                    //@ assert a == 1;
                    //@ assert b == 2;
                }
                """), dir);
    }


    @Test
    void returnCastConversions(@TempDir Path dir) throws Exception {
        prove("ReturnCastConversions", clazz("ReturnCastConversions", """
                static Integer boxedReturn() {
                    return (Integer) 42;
                }

                static int unboxedReturn() {
                    Integer a = Integer.valueOf(42);
                    return (int) a;
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer boxed = boxedReturn();
                    int unboxed = unboxedReturn();
                    //@ assert boxed != null;
                    //@ assert unboxed == 42;
                }
                """), dir);
    }

    @Test
    void returnConditionalConversions(@TempDir Path dir) throws Exception {
        prove("ReturnConditionalConversions", clazz("ReturnConditionalConversions", """
                static int primitiveReturn(boolean f) {
                    return f ? 1 : Integer.valueOf(42);
                }

                static Integer boxedReturn(boolean f) {
                    return f ? 1 : Integer.valueOf(42);
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int a = primitiveReturn(false);
                    Integer b = boxedReturn(true);
                    int c = b;
                    //@ assert a == 42;
                    //@ assert c == 1;
                }
                """), dir);
    }

    @Test
    void instanceFieldWriteCastAndConditionalConversions(@TempDir Path dir) throws Exception {
        prove("InstanceFieldWriteConversions",
            clazz("InstanceFieldWriteConversions", """
                    Integer wrapper;
                    int primitive;

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public void m() {
                        wrapper = (Integer) 42;
                        primitive = (int) Integer.valueOf(7);
                        boolean f = false;
                        wrapper = f ? 1 : Integer.valueOf(42);
                        primitive = f ? Integer.valueOf(9) : 0;
                        int a = wrapper;
                        int b = primitive;
                        //@ assert a == 42;
                        //@ assert b == 0;
                    }
                    """), dir);
    }

    @Test
    void arrayStoreCastAndConditionalConversions(@TempDir Path dir) throws Exception {
        prove("ArrayStoreConversions", clazz("ArrayStoreConversions", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] wrappers = new Integer[4];
                    int[] primitives = new int[4];
                    wrappers[0] = (Integer) 42;
                    primitives[0] = (int) Integer.valueOf(7);
                    boolean f = false;
                    wrappers[1] = f ? 1 : Integer.valueOf(42);
                    primitives[1] = f ? Integer.valueOf(9) : 0;
                    int a = wrappers[0];
                    int b = wrappers[1];
                    int c = primitives[0];
                    int d = primitives[1];
                    //@ assert a == 42;
                    //@ assert b == 42;
                    //@ assert c == 7;
                    //@ assert d == 0;
                }
                """), dir);
    }

    @Test
    void nullPrimitiveConditionalUnboxSplits(@TempDir Path dir) throws Exception {
        Proof proof = proof("NullPrimitiveConditionalUnboxSplit",
            clazz("NullPrimitiveConditionalUnboxSplit", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        boolean t = true;
                        int i = t ? null : 1;
                    }
                    """), "m", dir);
        assertFalse(proof.closed(), "the null branch must not silently verify");
        boolean falseGoal = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(falseGoal, () -> "expected null/false branch, got: " + proof.openGoals());
    }

    @Test
    void nullPrimitiveConditionalElseNullUnboxSplits(@TempDir Path dir) throws Exception {
        Proof proof = proof("NullPrimitiveConditionalElseNullUnboxSplit",
            clazz("NullPrimitiveConditionalElseNullUnboxSplit", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        boolean f = false;
                        int i = f ? 1 : null;
                    }
                    """), "m", dir);
        assertFalse(proof.closed(), "the null branch must not silently verify");
        boolean falseGoal = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(falseGoal, () -> "expected null/false branch, got: " + proof.openGoals());
    }

    @Test
    void nestedArrayInitializerBoxing(@TempDir Path dir) throws Exception {
        prove("NestedArrayInitializerBoxing",
            clazz("NestedArrayInitializerBoxing", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer[][] a = { { 1 }, { 2, 3 } };
                        int x = a[1][1];
                        //@ assert x == 3;
                    }
                    """), dir);
    }

    @Test
    void nestedArrayInitializerUnboxing(@TempDir Path dir) throws Exception {
        prove("NestedArrayInitializerUnboxing",
            clazz("NestedArrayInitializerUnboxing", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer x = 3;
                        int[][] a = { { 1 }, { 2, x } };
                        int y = a[1][1];
                        //@ assert y == 3;
                    }
                    """), dir);
    }

    @Test
    void topLevelArrayInitializerUnboxing(@TempDir Path dir) throws Exception {
        prove("TopLevelArrayInitializerUnboxing",
            clazz("TopLevelArrayInitializerUnboxing", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Integer x = 3;
                        int[] a = { 1, x };
                        Integer[] b = { 2, x };
                        //@ assert a[1] == 3;
                        //@ assert b[1].value == 3;
                    }
                    """), dir);
    }

    @Test
    void arrayCreationDimension(@TempDir Path dir) throws Exception {
        prove("ArrayCreationDimension", clazz("ArrayCreationDimension", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer n = 2;
                    int[] a = new int[n];
                    Integer m = 3;
                    Integer[] b = new Integer[m];
                    //@ assert a.length == 2;
                    //@ assert b.length == 3;
                }
                """), dir);
    }

    @Test
    void arrayCreationDimensionReturn(@TempDir Path dir) throws Exception {
        prove("ArrayCreationDimensionReturn", clazz("ArrayCreationDimensionReturn", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures \\result == 5;
                  @*/
                public static int m() {
                    Integer n = 2;
                    int[] a = new int[n];
                    Integer m = 3;
                    Integer[] b = new Integer[m];
                    return a.length + b.length;
                }
                """), dir);
    }

    @Test
    void arrayCreationDimensionContexts(@TempDir Path dir) throws Exception {
        prove("ArrayCreationDimensionContexts", clazz("ArrayCreationDimensionContexts", """
                int[] field;

                static int[] make(Integer n) {
                    return new int[n];
                }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public void m() {
                    Integer n = 2;
                    field = new int[n];
                    int[] returned = make(Integer.valueOf(3));
                    //@ assert field.length == 2;
                    //@ assert returned.length == 3;
                }
                """), dir);
    }

    @Test
    void assertConditionUnboxing(@TempDir Path dir) throws Exception {
        prove("AssertConditionUnboxing", clazz("AssertConditionUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean b = true;
                    assert b;
                    //@ assert true;
                }
                """), dir);
    }

    @Test
    void whileConditionUnboxing(@TempDir Path dir) throws Exception {
        prove("WhileConditionUnboxing", clazz("WhileConditionUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean z = false;
                    int i = 0;
                    while (z) {
                        i++;
                    }
                    //@ assert i == 0;
                }
                """), dir, true);
    }

    @Test
    void doWhileConditionUnboxing(@TempDir Path dir) throws Exception {
        prove("DoWhileConditionUnboxing", clazz("DoWhileConditionUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean z = false;
                    int i = 0;
                    do {
                        i++;
                    } while (z);
                    //@ assert i == 1;
                }
                """), dir, true);
    }

    @Test
    void forConditionUnboxing(@TempDir Path dir) throws Exception {
        prove("ForConditionUnboxing", clazz("ForConditionUnboxing", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Boolean z = false;
                    int i = 0;
                    for (; z; ) {
                        i++;
                    }
                    //@ assert i == 0;
                }
                """), dir, true);
    }

    @Test
    void annotatedArrayDimension(@TempDir Path dir) throws Exception {
        prove("AnnotatedArrayDimension", clazz("AnnotatedArrayDimension", """
                @java.lang.annotation.Target(java.lang.annotation.ElementType.TYPE_USE)
                @interface A { }

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    java.lang.Integer @A [] a = { 1 };
                    int x = a[0];
                    //@ assert x == 1;
                }
                """), dir);
    }

    @Test
    void arrayIndexWidensSmallWrappers(@TempDir Path dir) throws Exception {
        prove("ArrayIndexWidensSmallWrappers", clazz("ArrayIndexWidensSmallWrappers", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Byte b = Byte.valueOf((byte) 0);
                    Short s = Short.valueOf((short) 1);
                    Character c = Character.valueOf((char) 2);
                    int[] values = new int[] { 5, 6, 7 };
                    int x = values[b];
                    int y = values[s];
                    int z = values[c];
                    //@ assert x == 5;
                    //@ assert y == 6;
                    //@ assert z == 7;
                }
                """), dir);
    }

    @Test
    void conditionUnboxingNullSplits(@TempDir Path dir) throws Exception {
        Proof proof = proof("ConditionUnboxingNullSplits",
            clazz("ConditionUnboxingNullSplits", """
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Boolean z = null;
                        if (z) {
                        }
                    }
                    """), "m", dir);
        assertFalse(proof.closed(), "null condition unboxing must not silently verify");
        boolean falseGoal = proof.openGoals().stream().anyMatch(goal -> {
            String label = goal.node().getNodeInfo().getBranchLabel();
            boolean nullLabel = label != null && label.contains("Null");
            return nullLabel || goal.sequent().succedent().isEmpty();
        });
        assertTrue(falseGoal, () -> "expected null/false branch, got: " + proof.openGoals());
    }

    @Test
    void castToWrapperUnboxesOnAssignment(@TempDir Path dir) throws Exception {
        prove("CastToWrapperAssignment", clazz("CastToWrapperAssignment", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    int i = (Integer) a;
                    //@ assert i == 42;
                }
                """), dir);
    }

    @Test
    void compoundAssignmentArrayElementWithBoxedIndex(@TempDir Path dir) throws Exception {
        prove("BoxedIndexCompoundAssignment", clazz("BoxedIndexCompoundAssignment", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer idx = 0;
                    Integer[] boxed = new Integer[] { 1 };
                    boxed[idx] += 1;
                    int[] primitives = new int[] { 1 };
                    primitives[idx] += 1;
                    int boxedValue = boxed[0];
                    int primitiveValue = primitives[0];
                    //@ assert boxedValue == 2;
                    //@ assert primitiveValue == 2;
                }
                """), dir);
    }

    @Test
    void incrementArrayElementWithBoxedIndex(@TempDir Path dir) throws Exception {
        prove("BoxedIndexIncrement", clazz("BoxedIndexIncrement", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer idx = 0;
                    Integer[] boxed = new Integer[] { 1 };
                    boxed[idx]++;
                    int[] primitives = new int[] { 1 };
                    primitives[idx]++;
                    int boxedValue = boxed[0];
                    int primitiveValue = primitives[0];
                    //@ assert boxedValue == 2;
                    //@ assert primitiveValue == 2;
                }
                """), dir);
    }

    @Test
    void castToWrapperUnboxesOnStaticFieldStore(@TempDir Path dir) throws Exception {
        prove("CastToWrapperStaticFieldStore", clazz("CastToWrapperStaticFieldStore", """
                static int staticField;

                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer a = Integer.valueOf(42);
                    staticField = (Integer) a;
                    //@ assert staticField == 42;
                }
                """), dir);
    }

    @Test
    void usedCompoundAndIncrementArrayWithBoxedIndex(@TempDir Path dir) throws Exception {
        prove("UsedBoxedIndexArrayOps", clazz("UsedBoxedIndexArrayOps", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer idx = 0;
                    Integer[] boxed = new Integer[] { 1 };
                    int[] primitives = new int[] { 1 };
                    int boxedCompound = (boxed[idx] += 1);
                    int boxedPost = boxed[idx]++;
                    int boxedPre = ++boxed[idx];
                    int primitiveCompound = (primitives[idx] += 1);
                    int primitivePost = primitives[idx]++;
                    int primitivePre = ++primitives[idx];
                    //@ assert boxedCompound == 2;
                    //@ assert boxedPost == 2;
                    //@ assert boxedPre == 4;
                    //@ assert primitiveCompound == 2;
                    //@ assert primitivePost == 2;
                    //@ assert primitivePre == 4;
                }
                """), dir);
    }

}
