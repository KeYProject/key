/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.statement.GhostLabelStatement;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

class GhostLabelTest {
    private static Path resource(String name) {
        return HelperClassForTests.TESTCASE_DIRECTORY.resolve("ghostlabel").resolve(name);
    }

    @Test
    void parsesGhostLabelStatement() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(resource("structure/Structure.java"))) {
            var kjt = env.getJavaInfo().getAllKeYJavaTypes().stream()
                    .filter(it -> "Structure".equals(it.getFullName())).findFirst().orElseThrow();
            IProgramMethod method =
                env.getJavaInfo().getAllProgramMethodsLocallyDeclared(kjt).stream()
                        .filter(it -> "run".equals(it.getName())).findFirst().orElseThrow();

            JavaASTCollector collector =
                new JavaASTCollector(method.getBody(), GhostLabelStatement.class);
            collector.start();

            assertEquals(1, collector.getNodes().size());
            assertEquals("mark", ((GhostLabelStatement) collector.getNodes().head()).getLabel());
        }
    }

    private static boolean proves(KeYEnvironment<?> env, Contract contract) throws Exception {
        Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
        env.getProofControl().startAndWaitForAutoMode(proof);
        return proof.closed();
    }

    private static Contract contract(KeYEnvironment<?> env, String name) {
        return env.getProofContracts().stream()
                .filter(it -> name.equals(it.getTarget().name().toString())).findFirst()
                .orElseThrow();
    }

    @Test
    void ghostLabelIsTransparentForAutoProof() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(resource("transparent/Transparent.java"))) {
            assertTrue(proves(env, contract(env, "Transparent::run")),
                "the ghost label rule must be applied by auto mode and leave the final x == 2");
        }
    }

    @Test
    void duplicateGhostLabelIsRejected() {
        assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(resource("duplicate/Duplicate.java")).dispose());
    }

    @Test
    void oldWithGhostLabelCapturesHeap() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(resource("heap/HeapLabel.java"))) {
            assertTrue(proves(env, contract(env, "HeapLabel::run")),
                "\\old(mid, this.x) must evaluate to the heap value before the label");
        }
    }

    @Test
    void oldWithGhostLabelCapturesLocalVariable() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(resource("local/LocalLabel.java"))) {
            assertTrue(proves(env, contract(env, "LocalLabel::run")),
                "\\old(mark, y) must evaluate to the local variable value before the label");
        }
    }

    @Test
    void oldWithGhostLabelCapturesParameter() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(resource("parameter/ParameterLabel.java"))) {
            assertTrue(proves(env, contract(env, "ParameterLabel::run")),
                "\\old(mark, p) must evaluate to the parameter value before the label");
        }
    }

    @Test
    void oldWithUnknownGhostLabelIsRejected() {
        assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(resource("unknown/UnknownLabel.java")).dispose());
    }

    @Test
    void ghostLabelsWorkInClientProofs() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(resource("client/Client.java"))) {
            assertTrue(proves(env, contract(env, "Client::callee")),
                "the callee contract with a ghost label must prove");
            assertTrue(proves(env, contract(env, "Client::caller")),
                "a client using the callee contract must prove");
            assertTrue(proves(env, contract(env, "Client::inlineCaller")),
                "inlining a method with a ghost label and assertion must keep snapshots consistent");
        }
    }

    @Test
    void ghostLabelSnapshotIsFreshPerContractApplication() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(resource("contractfresh/ContractFreshness.java"))) {
            assertFalse(proves(env, contract(env, "ContractFreshness::badAssert")),
                "each contract application must use fresh snapshot variables, so x == 3 is not provable");
        }
    }

    @Test
    void oldWithVariableNotVisibleAtGhostLabelIsRejected() {
        assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(resource("unmapped/UnmappedLabel.java")).dispose());
    }

    @Test
    void enhancedForVariableIsSnapshotted() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(resource("enhancedfor/EnhancedForLabel.java"))) {
            var kjt = env.getJavaInfo().getAllKeYJavaTypes().stream()
                    .filter(it -> "EnhancedForLabel".equals(it.getFullName())).findFirst()
                    .orElseThrow();
            IProgramMethod method =
                env.getJavaInfo().getAllProgramMethodsLocallyDeclared(kjt).stream()
                        .filter(it -> "run".equals(it.getName())).findFirst().orElseThrow();
            JavaASTCollector collector =
                new JavaASTCollector(method.getBody(), GhostLabelStatement.class);
            collector.start();
            GhostLabelStatement label = (GhostLabelStatement) collector.getNodes().head();
            var spec = env.getServices().getSpecificationRepository().getGhostLabelSpec(label);
            assertTrue(spec.snapshots().keySet().stream()
                    .anyMatch(v -> "v".equals(v.name().toString())),
                "the enhanced-for variable must be part of the ghost label snapshot");
        }
    }
}
