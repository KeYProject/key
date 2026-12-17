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
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * End-to-end proofs for boxing and unboxing in enhanced-for loops.
 */
class AutoboxingEnhancedForTest {

    @BeforeAll
    static void enableJml() {
        var properties = new StrategyProperties();
        properties.setProperty(StrategyProperties.LOOP_OPTIONS_KEY,
            StrategyProperties.LOOP_SCOPE_EXPAND);
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(properties);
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

    private static String clazz(String className, String body) {
        return """
                public class %s {
                    %s
                }
                """.formatted(className, body);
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
                """), dir);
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
                """), dir);
    }

    @Test
    void enhancedForAsIfBody(@TempDir Path dir) throws Exception {
        prove("EnhancedForIfBody", clazz("EnhancedForIfBody", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = { 1, 2, 3 };
                    int s = 0;
                    if (true)
                        for (Integer x : a) {
                            s += x;
                        }
                    //@ assert s == 6;
                }
                """), dir);
    }

    @Test
    void enhancedForAsWhileBody(@TempDir Path dir) throws Exception {
        prove("EnhancedForWhileBody", clazz("EnhancedForWhileBody", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = { 1, 2, 3 };
                    int s = 0;
                    boolean first = true;
                    while (first)
                        for (Integer x : a) {
                            s += x;
                            first = false;
                            break;
                        }
                    //@ assert s == 1;
                }
                """), dir);
    }

    @Test
    void enhancedForAsLabelBody(@TempDir Path dir) throws Exception {
        prove("EnhancedForLabelBody", clazz("EnhancedForLabelBody", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = { 1, 2, 3 };
                    int s = 0;
                    label: for (Integer x : a) {
                        s += x;
                    }
                    //@ assert s == 6;
                }
                """), dir);
    }

    @Test
    void enhancedForSingleStatementBody(@TempDir Path dir) throws Exception {
        prove("EnhancedForSingleStmt", clazz("EnhancedForSingleStmt", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = { 1, 2, 3 };
                    int s = 0;
                    for (Integer x : a)
                        s += x;
                    //@ assert s == 6;
                }
                """), dir);
    }

    @Test
    void enhancedForBoxingCastIterable(@TempDir Path dir) throws Exception {
        prove("EnhancedForCastIterable", clazz("EnhancedForCastIterable", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Object o = new int[] { 1, 2, 3 };
                    int s = 0;
                    for (Integer x : (int[]) o) {
                        s += x;
                    }
                    //@ assert s == 6;
                }
                """), dir);
    }

    @Test
    void enhancedForUnboxingCastIterable(@TempDir Path dir) throws Exception {
        prove("EnhancedForUnboxingCastIterable", clazz("EnhancedForUnboxingCastIterable", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Object o = new Integer[] { 1, 2, 3 };
                    int s = 0;
                    for (int x : (Integer[]) o) {
                        s += x;
                    }
                    //@ assert s == 6;
                }
                """), dir);
    }

    @Test
    void enhancedForLoopContractWithoutConversion(@TempDir Path dir) throws Exception {
        prove("EnhancedForContract", clazz("EnhancedForContract", """
                /*@ normal_behavior
                  @ requires arr != null;
                  @ ensures \\result == (\\sum int i; 0 <= i && i < arr.length; arr[i]);
                  @ assignable \\nothing;
                  @*/
                public static int m(int[] arr) {
                    int sum = 0;

                    /*@ loop_contract normal_behavior
                      @ requires arr != null && 0 <= \\index && \\index <= arr.length;
                      @ requires sum == (\\sum int i; 0 <= i && i < \\index; arr[i]);
                      @ ensures sum == (\\sum int i; 0 <= i && i < arr.length; arr[i]);
                      @ assignable \\nothing;
                      @ decreases arr.length - \\index;
                      @*/
                    for (int el : arr) {
                        sum += el;
                    }

                    return sum;
                }
                """), dir);
    }
}
