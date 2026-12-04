/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.prover;

import org.key_project.prover.sequent.Sequent;
import org.key_project.util.lint.SharedStateLint;

import org.junit.jupiter.api.Test;

/** Applies {@link SharedStateLint} to the prover code of {@code key.ncore.calculus}. */
class SharedStateLintTest {

    @Test
    void provingPathHasNoUnprotectedSharedStaticState() throws Exception {
        SharedStateLint.assertNoUnprotectedSharedStaticState(SharedStateLintTest.class,
            Sequent.class, "org.key_project.prover");
    }
}
