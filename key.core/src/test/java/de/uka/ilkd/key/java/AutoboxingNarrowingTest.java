/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.logic.TermCreationException;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests constant narrowing, constant variables, wrapper name shadowing and invalid conversions
 * with the lazy autoboxing taclets.
 */
class AutoboxingNarrowingTest {

    @BeforeAll
    static void enableJml() {
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(new StrategyProperties());
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    private static Proof proof(String className, String source, Path dir) throws Exception {
        Path sub = Files.createDirectories(dir.resolve(className));
        Path file = sub.resolve(className + ".java");
        Files.writeString(file, source);

        KeYEnvironment<?> env = KeYEnvironment.load(file);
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

    private static void prove(String className, String source, Path dir) throws Exception {
        Proof proof = proof(className, source, dir);
        assertTrue(proof.closed(), () -> "Proof did not close. Open goals: " + proof.openGoals());
    }

    private static void assertInvalidConversionRejected(String className, String source,
            Path dir) throws Exception {
        Path sub = Files.createDirectories(dir.resolve(className));
        Path file = sub.resolve(className + ".java");
        Files.writeString(file, source);

        KeYEnvironment<?> env = KeYEnvironment.load(file);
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
            assertTrue(appliedCount >= 1,
                () -> "proof aborted before reaching the invalid conversion");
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
}
