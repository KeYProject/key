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

import org.key_project.logic.op.Operator;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests that the observers of a strongly connected component are limited in the class axioms
 * of every observer of the component.
 *
 * <p>
 * The invariant of the test classes contains the model method {@code positive}. The contract
 * of {@code positive} contains the invariant. The invariant and {@code positive} therefore
 * form a strongly connected component.
 * </p>
 */
class ClassAxiomLimitTest {
    /** The model method of the invariant is the first observer with a class axiom. */
    private static final String MODEL_METHOD_FIRST = """
            class ModelMethodFirst {
                int x;

                //@ model boolean positive() { return x > 0; }

                //@ invariant positive();

                //@ ensures true;
                void m() {}
            }
            """;

    /**
     * The model method {@code unrelated} is the first observer with a class axiom. Its
     * contract contains the invariant, but the invariant does not contain {@code unrelated}.
     */
    private static final String INVARIANT_FIRST = """
            class InvariantFirst {
                int x;

                //@ model boolean unrelated() { return x > 1; }

                //@ model boolean positive() { return x > 0; }

                //@ invariant positive();

                //@ ensures true;
                void m() {}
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
    void modelMethodIsLimitedIfItsAxiomsAreFirst(@TempDir Path dir) throws Exception {
        assertEquals(Set.of("ModelMethodFirst::positive$lmtd"),
            observersOfInvariantAxiom("ModelMethodFirst", MODEL_METHOD_FIRST, dir));
    }

    @Test
    void modelMethodIsLimitedIfTheInvariantIsReachedFirst(@TempDir Path dir) throws Exception {
        assertEquals(Set.of("InvariantFirst::positive$lmtd"),
            observersOfInvariantAxiom("InvariantFirst", INVARIANT_FIRST, dir));
    }

    /**
     * Returns the names of the observers in the replacewith term of the class invariant axiom
     * of the given class.
     */
    private static Set<String> observersOfInvariantAxiom(String className, String source,
            Path dir) throws Exception {
        final Path file = dir.resolve(className + ".java");
        Files.writeString(file, source);
        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            final var contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("m"))
                    .findFirst().orElseThrow();
            final Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            final Set<String> result = new TreeSet<>();
            for (NoPosTacletApp app : proof.openGoals().head().ruleAppIndex().tacletIndex()
                    .allNoPosTacletApps()) {
                if (!app.taclet().name().toString()
                        .equals("Class_invariant_axiom_for_" + className)) {
                    continue;
                }
                for (TacletGoalTemplate template : app.taclet().goalTemplates()) {
                    final OpCollector collector = new OpCollector();
                    ((JTerm) template.replaceWithExpressionAsObject()).execPostOrder(collector);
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
