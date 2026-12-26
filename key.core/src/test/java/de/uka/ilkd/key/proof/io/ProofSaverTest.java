/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.io;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.prover.sequent.Sequent;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ProofSaverTest {

    private Sequent parseProblem(String content) throws IOException {
        Services services = TacletForTests.services();
        KeyIO io = new KeyIO(services);
        KeyIO.Loader loader = io.load(content);
        return Objects.requireNonNull(loader.parseFile().loadProblem().getProblem(),
            "the problem file must contain a problem");
    }

    // the deprecated Proof constructor taking a Sequent is the one exercised by the saver
    @SuppressWarnings("deprecation")
    private Proof createProof(Sequent seq) {
        final InitConfig initConfig =
            new InitConfig(new Services(AbstractProfile.getDefaultProfile()));
        return new Proof("test", seq, null, initConfig.createTacletIndex(),
            initConfig.createBuiltInRuleIndex(), initConfig);
    }

    private Proof createProof(String content) throws IOException {
        return createProof(parseProblem(content));
    }

    void testSaveProblemToFile(String content) throws IOException {
        Sequent seq = parseProblem(content);
        Proof proof = createProof(seq);
        Path file = Files.createTempFile("proofSaveTest", ".key");
        String status = new ProofSaver(proof, file).save();
        assertNull(status);

        Sequent seq2 = parseProblem(content);

        assertEquals(seq, seq2);

        Files.deleteIfExists(file);
    }

    @Test
    void saveRelativePathWithoutParent() throws IOException {
        Proof proof = createProof("\\problem { true }");
        Path file = Paths.get("proofSaveRelative.key");
        try {
            String status = new ProofSaver(proof, file).save();

            assertNull(status);
            assertTrue(Files.exists(file));
        } finally {
            Files.deleteIfExists(file);
        }
    }

    @Test
    void saveTermProblemToFile() throws IOException {
        String content = "\\problem { true }";
        testSaveProblemToFile(content);
    }

    @Test
    void saveSequentProblemToFile() throws IOException {
        String content = "\\problem { true, false ==> false, false }";
        testSaveProblemToFile(content);
    }
}
