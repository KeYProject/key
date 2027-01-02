/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.Set;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Node;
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

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * End-to-end proofs that unboxing {@code Boolean} loop conditions preserves loop specifications.
 */
class AutoboxingLoopConditionTest {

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

    private static Proof prove(String className, String source, Path dir, String... expectedRules)
            throws Exception {
        Path sub = Files.createDirectories(dir.resolve(className));
        Path file = sub.resolve(className + ".java");
        Files.writeString(file, source);
        KeYEnvironment<?> env = KeYEnvironment.load(file);
        try {
            var contract = env.getProofContracts().stream()
                    .filter(c -> !c.isAuxiliary())
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getMethodDeclaration().getName().equals("m"))
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no contract for m"));
            Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();
            assertTrue(proof.closed(),
                () -> "Proof did not close. Open goals: " + proof.openGoals());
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
            return proof;
        } finally {
            env.dispose();
        }
    }

    private static String clazz(String className, String body) {
        return """
                public class %s {
                    %s
                }
                """.formatted(className, body);
    }

    @Test
    void whileLoopInvariantUnboxed(@TempDir Path dir) throws Exception {
        prove("WhileInvariant", clazz("WhileInvariant", """
                /*@ normal_behavior
                  @ requires n >= 0;
                  @ ensures \\result == n;
                  @ assignable \\nothing;
                  @*/
                public static int m(int n) {
                    int i = 0;
                    Boolean cond = Boolean.valueOf(i < n);
                    /*@ loop_invariant 0 <= i && i <= n && cond != null
                      @   && cond.value == (i < n);
                      @ assignable i, cond;
                      @ decreases n - i;
                      @*/
                    outer: while (cond) {
                        i++;
                        cond = Boolean.valueOf(i < n);
                    }
                    return i;
                }
                """), dir, "autoboxing_while_unbox", "loopScopeInvDia");
    }

    @Test
    void doWhileLoopInvariantUnboxed(@TempDir Path dir) throws Exception {
        prove("DoWhileInvariant", clazz("DoWhileInvariant", """
                /*@ normal_behavior
                  @ requires n > 0;
                  @ ensures \\result == n;
                  @ assignable \\nothing;
                  @*/
                public static int m(int n) {
                    int i = 0;
                    Boolean cond = Boolean.valueOf(i < n);
                    /*@ loop_invariant 0 <= i && i <= n && cond != null
                      @   && cond.value == (i < n);
                      @ assignable i, cond;
                      @ decreases n - i;
                      @*/
                    do {
                        i++;
                        cond = Boolean.valueOf(i < n);
                    } while (cond);
                    return i;
                }
                """), dir, "autoboxing_do_while_unbox", "loopScopeInvDia");
    }

    @Test
    void forLoopInvariantUnboxed(@TempDir Path dir) throws Exception {
        prove("ForInvariant", clazz("ForInvariant", """
                /*@ normal_behavior
                  @ requires n >= 0;
                  @ ensures \\result == n;
                  @ assignable \\nothing;
                  @*/
                public static int m(int n) {
                    int i = 0;
                    Boolean cond = Boolean.valueOf(i < n);
                    /*@ loop_invariant 0 <= i && i <= n && cond != null
                      @   && cond.value == (i < n);
                      @ assignable i, cond;
                      @ decreases n - i;
                      @*/
                    for (; cond; ) {
                        i++;
                        cond = Boolean.valueOf(i < n);
                    }
                    return i;
                }
                """), dir, "autoboxing_for_unbox", "loopScopeInvDia");
    }

    @Test
    void whileLoopContractUnboxed(@TempDir Path dir) throws Exception {
        prove("WhileContract", clazz("WhileContract", """
                /*@ normal_behavior
                  @ requires n >= 0;
                  @ ensures \\result == n;
                  @ assignable \\nothing;
                  @*/
                public static int m(int n) {
                    int i = 0;
                    Boolean cond = Boolean.valueOf(i < n);
                    /*@ loop_contract normal_behavior
                      @ requires n >= 0 && 0 <= i && i <= n && cond != null
                      @   && cond.value == (i < n);
                      @ ensures i == n;
                      @ assignable \\nothing;
                      @ decreases n - i;
                      @*/
                    while (cond) {
                        i++;
                        cond = Boolean.valueOf(i < n);
                    }
                    return i;
                }
                """), dir, "Loop Contract (Internal)");
    }
}
