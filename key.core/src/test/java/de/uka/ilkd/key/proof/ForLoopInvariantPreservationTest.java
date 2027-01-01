/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.init.ContractPO;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.speclang.Contract;

import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Pins that a JML loop invariant attached to a {@code for} loop survives the translation into the
 * proof and the subsequent {@code for}-to-{@code while} transformation. The example used here
 * failed to close because the invariants were dropped, leaving the loop goals open.
 */
class ForLoopInvariantPreservationTest {

    private static String settingsSnapshot;

    @BeforeAll
    static void snapshotSettings() {
        settingsSnapshot = ProofSettings.DEFAULT_SETTINGS.settingsToString();
    }

    @AfterAll
    static void restoreSettings() {
        ProofSettings.DEFAULT_SETTINGS.loadSettingsFromPropertyString(settingsSnapshot);
    }

    @Test
    void enhancedForInvariantIsNotAttachedToPlainForLoop() throws Exception {
        Path problem = Path.of(ForLoopInvariantPreservationTest.class
                .getResource("/testcase/loopInvariant/problem.key").toURI());
        try (KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getTypeByClassName("EnhancedAndPlainFor");
            Contract contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("m")
                            && pm.getContainerType().equals(type))
                    .findFirst().orElseThrow(
                        () -> new AssertionError("no contract for EnhancedAndPlainFor::m"));
            ContractPO po = contract.createProofObl(env.getInitConfig());
            Proof proof = env.createProof(po);
            env.getProofControl().startAndWaitForAutoMode(proof);
            List<LoopStatement> loops = new ArrayList<>();
            for (Goal goal : proof.openGoals()) {
                for (SequentFormula formula : goal.sequent()) {
                    collectLoops((JTerm) formula.formula(), loops);
                }
            }
            var specs = proof.getServices().getSpecificationStore();
            assertTrue(loops.stream()
                    .filter(loop -> loop.getGuardExpression() != null)
                    .anyMatch(loop -> specs.getLoopInvariant(loop) == null
                            && loop.getGuardExpression().toString().contains("i")
                            && loop.getGuardExpression().toString().contains("1")),
                "the plain for-loop must reach the proof without the enhanced-for invariant; loops: "
                    + loops);
        }
    }

    @Test
    void automaticProofClosesAddAndMultiply() throws Exception {
        Path keyFile = FindResources.getExampleDirectory()
                .resolve("heap/WeideEtAl_01_AddAndMultiply/AddAndMultiply_add.key");

        KeYEnvironment<?> env = KeYEnvironment.load(keyFile);
        try {
            Proof proof = env.getLoadedProof();
            env.getProofControl().startAndWaitForAutoMode(proof);
            assertTrue(proof.closed(),
                "auto mode left " + proof.openGoals().size()
                    + " goal(s) open; the for-loop invariants were not applied");
        } finally {
            env.dispose();
        }
    }

    private static void collectLoops(JTerm term, List<LoopStatement> loops) {
        if (!term.javaBlock().isEmpty() && term.javaBlock().program() != null) {
            var collector = new JavaASTCollector(term.javaBlock().program(), LoopStatement.class);
            collector.start();
            for (var node : collector.getNodes()) {
                loops.add((LoopStatement) node);
            }
        }
        for (int i = 0; i < term.arity(); i++) {
            collectLoops(term.sub(i), loops);
        }
    }
}
