/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks the translation of JML refining blocks ({@code //@ refining … //@ begin … //@ end}) into
 * KeY block contracts (JMLTK_GAPS §27/§28).
 */
class JmlRefiningBlockTest {

    @Test
    void refiningContractBecomesABlockContract() throws Exception {
        Path javaFile = HelperClassForTests.TESTCASE_DIRECTORY
                .resolve("jmltkfeatures/refining/RefiningBlock.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            var kjt = env.getJavaInfo().getKeYJavaType("RefiningBlock");
            List<BlockContract> blockContracts = new ArrayList<>();
            for (var pm : env.getJavaInfo().getAllProgramMethods(kjt)) {
                if (!pm.getName().equals("m")) {
                    continue;
                }
                var collector = new JavaASTCollector(pm.getBody(), StatementBlock.class);
                collector.start();
                for (var element : collector.getNodes()) {
                    for (BlockContract contract : ((StatementBlock) element).getBlockContracts()) {
                        blockContracts.add(contract);
                    }
                }
            }

            assertEquals(1, blockContracts.size(),
                "the refining contract must become exactly one block contract");
            BlockContract blockContract = blockContracts.getFirst();
            assertTrue(blockContract.getName().toLowerCase().contains("block contract"),
                "unexpected contract name: " + blockContract.getName());
            assertEquals(2, blockContract.getBlock().getBody().size(),
                "the refining block must keep the statements between begin and end");

            assertTrue(env.getServices().getJavaInfo()
                    .getContracts(blockContract.getTarget().getContainerType(),
                        blockContract.getTarget())
                    .stream()
                    .anyMatch(c -> c.getName().toLowerCase().contains("block contract")),
                "the block contract must be registered as a proof contract");
            assertFalse(env.getProofContracts().isEmpty(), "expected proof contracts");
            for (Contract contract : env.getProofContracts()) {
                assertNotNull(env.createProof(contract.createProofObl(env.getInitConfig())),
                    "the proof obligation of " + contract.getName() + " must be constructible");
            }
        } finally {
            env.dispose();
        }
    }
}
