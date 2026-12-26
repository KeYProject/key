/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.VariableSV;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.ProofIndependentSettings;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests {@link ClassAxioms}, which collects the class axiom taclets for {@link NotBlockedFeature}.
 */
@Timeout(value = 30, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
class ClassAxiomsTest {
    /**
     * The partial invariant axioms have a version whose added formula contains a schema variable
     * that only the assumes sequent instantiates. This version is left out.
     */
    @Test
    void axiomsForTermContainNoSchemaVariables(@TempDir Path dir) throws Exception {
        final GeneralSettings settings =
            ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        final boolean useJml = settings.isUseJML();
        settings.setUseJML(true);
        final Path file = Files.writeString(dir.resolve("C.java"), """
                final class C {
                    int x;
                    //@ invariant x > 0;
                    //@ ensures true;
                    void m() {}
                }
                """);
        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            final var contract = env.getProofContracts().stream().findFirst().orElseThrow();
            final Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            final TermBuilder tb = proof.getServices().getTermBuilder();
            final JTerm object = tb.func(new JFunction(new Name("o"),
                Objects.requireNonNull(Objects.requireNonNull(
                    proof.getServices().getJavaInfo().getKeYJavaType("C"), "type C").getSort(),
                    "sort of C")));
            final List<JTerm> terms =
                new ClassAxioms(proof.openGoals().head()).getAddedTerms(tb.inv(object));
            assertFalse(terms.isEmpty());
            assertTrue(terms.stream().noneMatch(ClassAxiomsTest::containsSchemaVariable),
                terms::toString);
        } finally {
            settings.setUseJML(useJml);
        }
    }

    private static boolean containsSchemaVariable(JTerm term) {
        return term.op() instanceof SchemaVariable && !(term.op() instanceof VariableSV)
                || term.subs().exists(ClassAxiomsTest::containsSchemaVariable);
    }
}
