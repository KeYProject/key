/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Set;
import java.util.TreeSet;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.OpCollector;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.logic.op.Operator;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.SequentFormula;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests which observers are limited in the class axioms. An observer is limited if it belongs
 * to a cycle of definitions and contracts and if its arguments are not all arguments of the find
 * term.
 */
class ClassAxiomLimitTest {
    private static final int MAX_STEPS = 5000;

    /** The model method is declared before the invariant. */
    private static final String MODEL_METHOD_FIRST = """
            class ModelMethodFirst {
                /*@ nullable @*/ ModelMethodFirst next;

                //@ model boolean nextOk() { return next != null ==> \\invariant_for(next); }

                //@ invariant nextOk();

                //@ ensures true;
                void m() {}
            }
            """;

    /** The first model method is not part of the cycle, but its definition contains it. */
    private static final String INVARIANT_FIRST = """
            class InvariantFirst {
                /*@ nullable @*/ InvariantFirst next;

                //@ model boolean unrelated() { return \\invariant_for(this); }

                //@ model boolean nextOk() { return next != null ==> \\invariant_for(next); }

                //@ invariant nextOk();

                //@ ensures true;
                void m() {}
            }
            """;

    /** The cycle contains a contract. The precondition contains the invariant of the next node. */
    private static final String CONTRACT = """
            final class Contract {
                /*@ nullable @*/ Contract next;
                int x;

                /*@ public model_behavior
                  @   requires next != null ==> \\invariant_for(next);
                  @   ensures \\result ==> x > 0;
                  @ model boolean ok() { return x > 0 && (next != null ==> next.x > 0); }
                  @*/

                //@ invariant ok();

                //@ requires n != null;
                //@ ensures true;
                void m(Contract n) { next = n; }
            }
            """;

    private static boolean useJml;

    @BeforeAll
    static void enableJml() {
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
    }

    @Test
    void cycleOfDefinitionsIsLimitedWhereArgumentsChange(@TempDir Path dir) throws Exception {
        for (String name : new String[] { "ModelMethodFirst", "InvariantFirst" }) {
            final String source =
                name.equals("ModelMethodFirst") ? MODEL_METHOD_FIRST : INVARIANT_FIRST;
            assertEquals(Set.of(name + "::nextOk"),
                observersOfAxiom("Class_invariant_axiom_for_" + name, name, source, dir));
            assertEquals(Set.of("java.lang.Object::$inv$lmtd"),
                observersOfAxiom("Definition_axiom_for_nextOk_in_" + name, name, source, dir));
        }
    }

    @Test
    void cycleWithContractIsLimitedWhereArgumentsChange(@TempDir Path dir) throws Exception {
        assertEquals(Set.of("Contract::ok"), observersOfAxiom("Class_invariant_axiom_for_Contract",
            "Contract", CONTRACT, dir));
        assertEquals(
            Set.of("Contract::ok", "java.lang.Object::$inv", "java.lang.Object::$inv$lmtd"),
            observersOfAxiom("Contract_axiom_for_ok_in_Contract", "Contract", CONTRACT, dir));
    }

    /** The contract of {@code m} cannot be proven. */
    @Test
    void proofSearchStopsForCycleWithContract(@TempDir Path dir) throws Exception {
        try (KeYEnvironment<?> env = load("Contract", CONTRACT, dir)) {
            final Proof proof = createProof(env);
            final ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.setMaxRuleApplications(MAX_STEPS);
            starter.start();
            assertFalse(proof.closed());
            assertTrue(proof.countNodes() < MAX_STEPS, () -> proof.countNodes() + " nodes");
        }
    }

    private static KeYEnvironment<?> load(String className, String source, Path dir)
            throws Exception {
        final Path file = Files.createDirectories(dir.resolve(className))
                .resolve(className + ".java");
        Files.writeString(file, source);
        return KeYEnvironment.load(file);
    }

    private static Proof createProof(KeYEnvironment<?> env) throws Exception {
        final var contract = env.getProofContracts().stream()
                .filter(c -> c.getTarget() instanceof IProgramMethod pm
                        && pm.getName().equals("m"))
                .findFirst().orElseThrow();
        return env.createProof(contract.createProofObl(env.getInitConfig()));
    }

    /**
     * Returns the names of the observers in the replacewith and add parts of the taclet with the
     * given name.
     */
    private static Set<String> observersOfAxiom(String tacletName, String className,
            String source, Path dir) throws Exception {
        try (KeYEnvironment<?> env = load(className, source, dir)) {
            final Proof proof = createProof(env);
            final Set<String> result = new TreeSet<>();
            for (NoPosTacletApp app : proof.openGoals().head().ruleAppIndex().tacletIndex()
                    .allNoPosTacletApps()) {
                if (!app.taclet().name().toString().equals(tacletName)) {
                    continue;
                }
                for (TacletGoalTemplate template : app.taclet().goalTemplates()) {
                    final OpCollector collector = new OpCollector();
                    for (SequentFormula added : template.sequent()) {
                        added.formula().execPostOrder(collector);
                    }
                    if (template.replaceWithExpressionAsObject() instanceof JTerm replacewith) {
                        replacewith.execPostOrder(collector);
                    }
                    for (Operator op : collector.ops()) {
                        if (op instanceof IObserverFunction) {
                            result.add(op.name().toString());
                        }
                    }
                }
            }
            return result;
        }
    }
}
