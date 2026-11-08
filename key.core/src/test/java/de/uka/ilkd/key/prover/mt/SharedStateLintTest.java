/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.mt;

import de.uka.ilkd.key.proof.Goal;

import org.key_project.util.lint.SharedStateLint;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;

/**
 * Applies {@link SharedStateLint} to the packages of {@code key.core} that run during proof
 * search.
 */
public final class SharedStateLintTest {

    @Test
    public void provingPathHasNoUnprotectedSharedStaticState() throws Exception {
        SharedStateLint.assertNoUnprotectedSharedStaticState(SharedStateLintTest.class,
            Goal.class,
            "de.uka.ilkd.key.rule",
            "de.uka.ilkd.key.strategy",
            "de.uka.ilkd.key.proof",
            "de.uka.ilkd.key.logic",
            "de.uka.ilkd.key.prover");
    }
}
