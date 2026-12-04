/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.prover.rules.matcher;

import org.key_project.prover.rules.matcher.vm.VMProgramInterpreter;
import org.key_project.util.lint.SharedStateLint;

import org.junit.jupiter.api.Test;

/** Applies {@link SharedStateLint} to the prover code of {@code key.ncore.matcher}. */
class SharedStateLintTest {

    @Test
    void provingPathHasNoUnprotectedSharedStaticState() throws Exception {
        SharedStateLint.assertNoUnprotectedSharedStaticState(SharedStateLintTest.class,
            VMProgramInterpreter.class, "org.key_project.prover");
    }
}
