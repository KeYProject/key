/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm.mcp.tools;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.scripts.ScriptCommandAst;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The {@code let}/{@code letf} abbreviation introduced by {@code let_abbrev} must be stored in
 * the proof's abbreviation map, so it survives the script engine and is visible to later parses
 * and the pretty printer.
 */
class ProofScriptAbbreviationTest {

    private KeYEnvironment<DefaultUserInterfaceControl> env;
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

    @Test
    void letAbbrevIsPersistedInTheProof() {
        var command = new ScriptCommandAst("let", Map.of("@c", "p & q"), List.of());
        String result = ProofScriptRunner.run(proof, env.getUi(), "let_abbrev", List.of(command));
        assertFalse(result.startsWith("Error"), result);
        assertTrue(proof.abbreviations().containsAbbreviation("c"),
            "let_abbrev must persist the abbreviation in the proof's abbreviation map");
        assertNotNull(proof.abbreviations().getTerm("c"));
    }

    @Test
    void letAbbrevRejectsMissingNameOrTerm() {
        var error = SequentEditingTools.letAbbrevValidationError(Map.of());
        assertTrue(error != null && error.startsWith("Error"),
            "a blank let_abbrev must be rejected: " + error);
        assertTrue(SequentEditingTools.letAbbrevValidationError(
            Map.of("name", "c", "term", "p & q")) == null);
    }
}
