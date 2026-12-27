/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm.mcp.tools;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletApp;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * The {@code goal} index of the proof tools must use the same numbering as the
 * {@code select number:<n>} proof-script command (which numbers {@code proof.openEnabledGoals()}).
 * Otherwise a model that inspects a branch with {@code list_branches} applies rules to a
 * different branch.
 */
class ProofScriptRunnerGoalOrderTest {

    private KeYEnvironment<?> env;
    private Proof proof;

    @BeforeEach
    void setUp() throws Exception {
        Path location =
            Paths.get("src/test/resources/org/key_project/key/llm/mcp/tools/explore.key");
        Assumptions.assumeTrue(Files.exists(location), "File explore.key not found.");
        env = KeYEnvironment.load(location);
        proof = env.getLoadedProof();
    }

    @AfterEach
    void tearDown() {
        if (env != null) {
            env.dispose();
        }
        env = null;
        proof = null;
    }

    /** Splits the single goal on {@code q} via the {@code cut} taclet, producing two open goals. */
    private void splitOnQ() throws Exception {
        Goal goal = proof.openGoals().iterator().next();
        JTerm q = new KeyIO(env.getServices(), goal.getLocalNamespaces()).parseExpression("q");
        Taclet cut = proof.getEnv().getInitConfigForEnvironment()
                .lookupActiveTaclet(new Name("cut"));
        TacletApp app = NoPosTacletApp.createNoPosTacletApp(cut);
        SchemaVariable sv = app.uninstantiatedVars().iterator().next();
        app = app.addCheckedInstantiation(sv, q, env.getServices(), true);
        goal.apply(app);
    }

    @Test
    void resolveGoalIndexUsesSelectNumberOrdering() throws Exception {
        splitOnQ();
        assertEquals(2, proof.openGoals().size(), "test requires a two-goal proof");

        List<Goal> byNumber = List.of(proof.openEnabledGoals().toArray(new Goal[0]));
        for (int i = 0; i < byNumber.size(); i++) {
            assertEquals(byNumber.get(i), ProofScriptRunner.resolveGoal(proof,
                new ProofScriptRunner.Index(i)), "index " + i + " must match select number:" + i);
        }
    }

    @Test
    void goalsInSelectOrderMatchesOpenEnabledGoals() throws Exception {
        splitOnQ();
        List<Goal> bySelect =
            ProofScriptRunner.goalsInSelectOrder(proof);
        List<Goal> enabled = List.of(proof.openEnabledGoals().toArray(new Goal[0]));
        assertEquals(enabled.size(), bySelect.size());
        for (int i = 0; i < enabled.size(); i++) {
            assertEquals(enabled.get(i), bySelect.get(i), "position " + i);
        }
    }
}
