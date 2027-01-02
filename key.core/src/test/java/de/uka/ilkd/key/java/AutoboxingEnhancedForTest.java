/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.function.Predicate;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.statement.EnhancedFor;
import de.uka.ilkd.key.java.ast.statement.For;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.PosInProgram;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.metaconstruct.AutoboxingEnhancedForElimination;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.speclang.LoopContract;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * End-to-end proofs for boxing and unboxing in enhanced-for loops.
 */
class AutoboxingEnhancedForTest {

    private static Configuration proofSettings;
    private static boolean useJml;

    @BeforeAll
    static void enableJml() {
        proofSettings = ProofSettings.DEFAULT_SETTINGS.asConfiguration();
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        var properties = new StrategyProperties();
        properties.setProperty(StrategyProperties.LOOP_OPTIONS_KEY,
            StrategyProperties.LOOP_SCOPE_EXPAND);
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(properties);
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofSettings.DEFAULT_SETTINGS.readSettings(proofSettings);
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
    }

    private static Proof proof(String className, String source, Path dir) throws Exception {
        return proof(className, source, dir, null);
    }

    private static Proof proof(String className, String source, Path dir, String loopTreatment)
            throws Exception {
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
            if (loopTreatment != null) {
                var properties =
                    proof.getSettings().getStrategySettings().getActiveStrategyProperties();
                properties.setProperty(StrategyProperties.LOOP_OPTIONS_KEY, loopTreatment);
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
        prove(className, source, dir, null);
    }

    private static void prove(String className, String source, Path dir, String loopTreatment)
            throws Exception {
        Proof proof = proof(className, source, dir, loopTreatment);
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

    @Test
    void enhancedForBoxingLoopInvariant(@TempDir Path dir) throws Exception {
        prove("EnhancedForBoxingInvariant", clazz("EnhancedForBoxingInvariant", """
                /*@ normal_behavior
                  @ requires arr != null;
                  @ ensures \\result == arr.length;
                  @ assignable \\nothing;
                  @*/
                public static int m(int[] arr) {
                    int count = 0;

                    /*@ loop_invariant
                      @   arr != null && 0 <= \\index && \\index <= arr.length
                      @   && count == \\index;
                      @ assignable count;
                      @ decreases arr.length - \\index;
                      @*/
                    for (Integer el : arr) {
                        count++;
                    }

                    return count;
                }
                """), dir, StrategyProperties.LOOP_SCOPE_INV_TACLET);
    }

    @Test
    void enhancedForUnboxingLoopInvariant(@TempDir Path dir) throws Exception {
        prove("EnhancedForUnboxingInvariant", clazz("EnhancedForUnboxingInvariant", """
                /*@ normal_behavior
                  @ requires arr != null
                  @   && (\\forall int i; 0 <= i && i < arr.length; arr[i] != null);
                  @ ensures \\result == arr.length;
                  @ assignable \\nothing;
                  @*/
                public static int m(Integer[] arr) {
                    int count = 0;

                    /*@ loop_invariant
                      @   arr != null && 0 <= \\index && \\index <= arr.length
                      @   && count == \\index;
                      @ assignable count;
                      @ decreases arr.length - \\index;
                      @*/
                    for (int el : arr) {
                        count++;
                    }

                    return count;
                }
                """), dir, StrategyProperties.LOOP_SCOPE_INV_TACLET);
    }

    @Test
    void enhancedForUnboxingLoopContract(@TempDir Path dir) throws Exception {
        prove("EnhancedForUnboxingContract", clazz("EnhancedForUnboxingContract", """
                /*@ normal_behavior
                  @ requires arr != null;
                  @ ensures \\result == arr.length;
                  @ assignable \\nothing;
                  @*/
                public static int m(Integer[] arr) {
                    int count = 0;

                    /*@ loop_contract normal_behavior
                      @ requires arr != null && 0 <= \\index && \\index <= arr.length;
                      @ requires (\\forall int i; 0 <= i && i < arr.length; arr[i] != null);
                      @ requires count == \\index;
                      @ ensures count == arr.length;
                      @ assignable \\nothing;
                      @ decreases arr.length - \\index;
                      @*/
                    for (int el : arr) {
                        count++;
                    }

                    return count;
                }
                """), dir);
    }

    @Test
    void enhancedForBoxingLoopContractRetargeting(@TempDir Path dir) throws Exception {
        assertRetargetedLoopContract("EnhancedForBoxingContractRetarget",
            clazz("EnhancedForBoxingContractRetarget", """
                    /*@ normal_behavior
                      @ requires arr != null;
                      @ ensures \\result == arr.length;
                      @ assignable \\nothing;
                      @*/
                    public static int m(int[] arr) {
                        int count = 0;

                        /*@ loop_contract normal_behavior
                          @ requires arr != null && 0 <= \\index && \\index <= arr.length;
                          @ requires count == \\index;
                          @ ensures count == arr.length;
                          @ assignable \\nothing;
                          @ decreases arr.length - \\index;
                          @*/
                        for (Integer el : arr) {
                            count++;
                        }

                        return count;
                    }
                    """), dir);
    }

    @Test
    void enhancedForUnboxingLoopContractRetargeting(@TempDir Path dir) throws Exception {
        assertRetargetedLoopContract("EnhancedForUnboxingContractRetarget",
            clazz("EnhancedForUnboxingContractRetarget", """
                    /*@ normal_behavior
                      @ requires arr != null;
                      @ ensures \\result == arr.length;
                      @ assignable \\nothing;
                      @*/
                    public static int m(Integer[] arr) {
                        int count = 0;

                        /*@ loop_contract normal_behavior
                          @ requires arr != null && 0 <= \\index && \\index <= arr.length;
                          @ requires (\\forall int i; 0 <= i && i < arr.length; arr[i] != null);
                          @ requires count == \\index;
                          @ ensures count == arr.length;
                          @ assignable \\nothing;
                          @ decreases arr.length - \\index;
                          @*/
                        for (int el : arr) {
                            count++;
                        }

                        return count;
                    }
                    """), dir);
    }

    private static void assertRetargetedLoopContract(String className, String source, Path dir)
            throws Exception {
        Path sub = Files.createDirectories(dir.resolve(className));
        Path file = sub.resolve(className + ".java");
        Files.writeString(file, source);
        KeYEnvironment<?> env = KeYEnvironment.load(file);
        try {
            Services services = env.getServices();
            IProgramMethod pm = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod method
                            && method.getMethodDeclaration().getName().equals("m"))
                    .map(c -> (IProgramMethod) c.getTarget())
                    .findFirst()
                    .orElseThrow(() -> new AssertionError("no contract for m"));
            SpecificationRepository repository = services.getSpecificationRepository();

            JavaASTCollector loopCollector =
                new JavaASTCollector(pm.getBody(), EnhancedFor.class);
            loopCollector.start();
            assertEquals(1, loopCollector.getNodes().size());
            EnhancedFor original = (EnhancedFor) loopCollector.getNodes().get(0);
            assertEquals(1, repository.getLoopContracts(original).size());

            ExecutionContext ec =
                KeYJavaASTFactory.executionContext(pm.getContainerType(), pm, null);
            SVInstantiations svInst = SVInstantiations.EMPTY_SVINSTANTIATIONS.add(
                PosInProgram.TOP, PosInProgram.TOP, ec, original, services);
            ProgramElement[] transformedElements =
                new AutoboxingEnhancedForElimination(original).transform(original, services,
                    svInst);
            assertEquals(1, transformedElements.length);

            JavaASTCollector forCollector =
                new JavaASTCollector(transformedElements[0], For.class);
            forCollector.start();
            assertEquals(1, forCollector.getNodes().size());
            For transformed = (For) forCollector.getNodes().get(0);

            ImmutableSet<LoopContract> retargetedContracts =
                repository.getLoopContracts(transformed);
            assertEquals(1, retargetedContracts.size());
            LoopContract retargeted = retargetedContracts.iterator().next();
            assertFalse(retargeted.isOnBlock());
            assertSame(transformed, retargeted.getLoop());
            assertTrue(repository.getLoopContracts(retargeted.getBlock()).isEmpty());

            LocalVariableDeclaration indexDeclaration =
                (LocalVariableDeclaration) transformed.getInitializers().get(0);
            ProgramVariable index =
                (ProgramVariable) indexDeclaration.getVariables().get(0).getProgramVariable();
            final TermBuilder tb = services.getTermBuilder();
            JTerm precondition = retargeted.getPrecondition(
                services.getTypeConverter().getHeapLDT().getHeap(), services);
            assertTrue(containsTerm(precondition, term -> term.equals(tb.var(index))));
            assertFalse(containsTerm(precondition, term -> term.equals(tb.index())));
        } finally {
            env.dispose();
        }
    }

    private static boolean containsTerm(JTerm term, Predicate<JTerm> predicate) {
        if (predicate.test(term)) {
            return true;
        }
        for (JTerm sub : term.subs()) {
            if (containsTerm(sub, predicate)) {
                return true;
            }
        }
        return false;
    }

    @Test
    void enhancedForBoxingLabeledContinue(@TempDir Path dir) throws Exception {
        prove("EnhancedForBoxingLabel", clazz("EnhancedForBoxingLabel", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    int[] a = { 1, 2, 3 };
                    int s = 0;
                    outer: for (Integer x : a) {
                        if (x == 2) {
                            continue outer;
                        }
                        s += x;
                    }
                    //@ assert s == 4;
                }
                """), dir);
    }

    @Test
    void enhancedForUnboxingLabeledContinue(@TempDir Path dir) throws Exception {
        prove("EnhancedForUnboxingLabel", clazz("EnhancedForUnboxingLabel", """
                /*@ normal_behavior
                  @ requires true;
                  @ ensures true;
                  @*/
                public static void m() {
                    Integer[] a = { 1, 2, 3 };
                    int s = 0;
                    outer: for (int x : a) {
                        if (x == 2) {
                            continue outer;
                        }
                        s += x;
                    }
                    //@ assert s == 4;
                }
                """), dir);
    }
}
