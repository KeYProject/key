/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import de.uka.ilkd.key.prover.impl.DefaultGoalChooser;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertNull;

/**
 * Regression test for initialising a goal chooser without proof or goals.
 */
class DefaultGoalChooserNullTest {

    @Test
    void initWithoutProofOrGoalsDoesNotThrow() {
        DefaultGoalChooser chooser = new DefaultGoalChooser();

        assertDoesNotThrow(() -> chooser.init(null, null));
        assertNull(chooser.getNextGoal());
    }
}
