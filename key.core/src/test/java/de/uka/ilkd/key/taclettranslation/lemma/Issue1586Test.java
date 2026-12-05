/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.taclettranslation.lemma;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.proof.init.ProblemInitializer;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.rule.Taclet;

import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #1586: axioms are not added for proving user-defined taclets.
 * <p>
 * {@code userRule.key} defines the taclet {@code replaceF}, {@code userAxiom.key} the axiom taclet
 * {@code closeRule}. Proving {@code replaceF} (File → Prove → User-Defined Taclets, i.e.
 * {@link TacletLoader.TacletFromFileLoader} plus {@link TacletSoundnessPOLoader}) must offer
 * {@code closeRule} in the generated proof obligation, but it does not:
 * {@code TacletSoundnessPOLoader.loadAxioms()} returns the empty set, because the axiom file is
 * parsed into a throw-away {@code InitConfig}.
 */
class Issue1586Test {

    private static Path testcase(String file) throws Exception {
        Path p = Paths.get(
            Issue1586Test.class.getResource("/testcase/issues/1586/" + file).toURI());
        assertTrue(Files.isRegularFile(p), "missing testcase file: " + p);
        return p;
    }

    @Test
    void axiomTacletIsAvailableInTheTacletProof() throws Exception {
        Path tacletFile = testcase("userRule.key");
        Path axiomFile = testcase("userAxiom.key");

        Profile profile = new JavaProfile();
        ProblemInitializer problemInitializer =
            new ProblemInitializer(null, new Services(profile), null);
        TacletLoader loader = new TacletLoader.TacletFromFileLoader(null, null, problemInitializer,
            profile, tacletFile, List.of(axiomFile));

        TacletSoundnessPOLoader poloader = new TacletSoundnessPOLoader(null, infos -> {
            ImmutableSet<Taclet> result = DefaultImmutableSet.nil();
            for (var info : infos) {
                if (!info.isAlreadyInUse()) {
                    result = result.add(info.getTaclet());
                }
            }
            return result;
        }, true, loader, loader.getProofEnvForTaclets().getInitConfigForEnvironment(), true);

        poloader.startSynchronously();
        ProofAggregate aggregate = poloader.getResultingProof();
        assertNotNull(aggregate, "no proof obligation was generated for replaceF");
        Proof proof = aggregate.getFirstProof();
        assertNotNull(proof, "no proof obligation was generated for replaceF");

        boolean hasCloseRule = false;
        for (Taclet taclet : proof.getInitConfig().getTaclets()) {
            if (taclet.name().toString().equals("closeRule")) {
                hasCloseRule = true;
            }
        }
        assertTrue(hasCloseRule,
            "the axiom taclet 'closeRule' from userAxiom.key must be available in the side proof "
                + "for replaceF");
    }
}
