/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Path;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Pins the registration order of class level JML specifications. The order of the class invariants
 * determines the conjunct order of the generated class invariant axiom, so recorded proofs only
 * replay when the order matches the pre-takeover front-end: implicit non-null field invariants
 * first, then the explicit invariants in source order.
 */
class JmlClassSpecOrderTest {

    @Test
    void classInvariantsKeepSourceOrder() throws Exception {
        // Perm declares four class level JML blocks: two explicit invariants first (pIdx range),
        // then the ghost sequences, and finally c.length == a.length.
        Path keyFile =
            FindResources.getExampleDirectory().resolve("heap/permutedSum/perm.key");

        KeYEnvironment<?> env = KeYEnvironment.load(keyFile);
        try {
            var kjt = env.getJavaInfo().getTypeByClassName("Perm");
            List<String> invariants = env.getServices().getClassAxiomComputer()
                    .getClassInvariants(kjt).stream()
                    .map(inv -> inv.getOriginalInv().toString())
                    .toList();

            assertTrue(invariants.size() > 2,
                "expected the Perm invariants, but got " + invariants);
            assertTrue(invariants.get(0).contains("Perm::#a"),
                "the implicit non-null field invariant must come first, but was "
                    + invariants.get(0));
            assertTrue(invariants.get(1).contains("pIdx"),
                "the first explicit invariant must come second, but was " + invariants.get(1));
            assertTrue(invariants.get(invariants.size() - 1).contains("seqLen"),
                "the last explicit invariant must come last, but was "
                    + invariants.get(invariants.size() - 1));
        } finally {
            env.dispose();
        }
    }
}
