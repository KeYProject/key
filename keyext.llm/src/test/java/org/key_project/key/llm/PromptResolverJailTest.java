/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The {@code @file} markup must never read files outside the model jail. A rejected reference
 * (absolute path outside the jail, {@code ..} escape, symlink escape) resolves to an error
 * placeholder instead of embedding the file content.
 */
class PromptResolverJailTest {

    private KeYEnvironment<?> env;
    private Proof proof;
    private LlmSession session;

    @BeforeEach
    void setUp() throws Exception {
        Path location =
            Paths.get("src/test/resources/org/key_project/key/llm/mcp/tools/explore.key");
        Assumptions.assumeTrue(Files.exists(location), "File explore.key not found.");
        env = KeYEnvironment.load(location);
        proof = env.getLoadedProof();
        session = new LlmSession("https://example.invalid", "token", "model");
    }

    @AfterEach
    void tearDown() {
        if (env != null) {
            env.dispose();
        }
        env = null;
        proof = null;
    }

    private PromptResolver.Context ctx() {
        return new PromptResolver.Context() {
            @Override
            public Proof proof() {
                return proof;
            }

            @Override
            public de.uka.ilkd.key.proof.Node node() {
                return null;
            }
        };
    }

    @Test
    void absolutePathOutsideTheJailIsNotRead(@TempDir Path outside) throws Exception {
        Path secret = outside.resolve("secret.txt");
        Files.writeString(secret, "TOP-SECRET-CONTENT");

        PromptResolver.Result r =
            PromptResolver.resolve("look at @" + secret.toAbsolutePath(), session, ctx());

        assertFalse(r.text().contains("TOP-SECRET-CONTENT"),
            "@file must not embed a file outside the model jail: " + r.text());
    }

    @Test
    void relativeTraversalOutsideTheJailIsNotRead(@TempDir Path outside) throws Exception {
        Path secret = outside.resolve("secret.txt");
        Files.writeString(secret, "TOP-SECRET-CONTENT");
        var cwd = Path.of("").toAbsolutePath();
        Assumptions.assumeTrue(java.util.Objects.equals(cwd.getRoot(), secret.getRoot()),
            "cannot express a relative path across file system roots");
        String relative = cwd.relativize(secret.toAbsolutePath()).toString().replace('\\', '/');

        PromptResolver.Result r =
            PromptResolver.resolve("look at @" + relative, session, ctx());

        assertFalse(r.text().contains("TOP-SECRET-CONTENT"),
            "@file must not follow .. segments out of the model jail: " + r.text());
    }

    @Test
    void rejectedReferenceProducesAPlaceholder(@TempDir Path outside) throws Exception {
        Path secret = outside.resolve("secret.txt");
        Files.writeString(secret, "TOP-SECRET-CONTENT");

        PromptResolver.Result r =
            PromptResolver.resolve("look at @" + secret.toAbsolutePath(), session, ctx());

        assertTrue(r.text().contains("file not found") || r.text().contains("outside"),
            "a rejected reference should be reported: " + r.text());
    }
}
