/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.ProgramMethod;
import de.uka.ilkd.key.macros.LemmaScriptMacro;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks the translation and verification of JML {@code \lemma} declarations: a lemma becomes a
 * boolean model method whose contract is the lemma, its {@code \by} script proves the contract
 * proof obligation, and {@code use_lemma} inside a script assumes the invoked lemma's contract
 * (JMLTK_GAPS §30).
 */
class JmlLemmaTest {

    @Test
    void lemmaContractsAreProvedByTheirScripts() throws Exception {
        Path javaFile = HelperClassForTests.TESTCASE_DIRECTORY
                .resolve("jmltkfeatures/lemma/LemmaExample.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            List<Contract> lemmas = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof ProgramMethod pm && pm.isLemma())
                    .toList();
            assertEquals(3, lemmas.size(),
                "expected the contracts of the three lemma declarations: " + lemmas);

            for (Contract lemma : lemmas) {
                Proof proof = env.createProof(lemma.createProofObl(env.getInitConfig()));
                LemmaScriptMacro macro = new LemmaScriptMacro();
                assertTrue(macro.canApplyTo(proof, proof.openGoals(), null),
                    "the lemma script macro must apply to the contract proof of "
                        + lemma.getName());
                macro.applyTo(env.getUi(), proof, proof.openGoals(), null,
                    env.getUi().getProofControl().getDefaultProverTaskListener());
                assertTrue(proof.closed(),
                    "the lemma script must close the proof of " + lemma.getName()
                        + "; open goals: " + proof.openGoals());
            }
            assertFalse(lemmas.isEmpty());
        } finally {
            env.dispose();
        }
    }
}
