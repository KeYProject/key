/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx;

import java.util.List;
import javafx.geometry.Rectangle2D;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/** Tests for the reachability guard of the persisted window bounds. */
class PreferenceSaverFTest {

    @Test
    void rejectsMinimizedOffscreenWindows() {
        List<Rectangle2D> screens = List.of(new Rectangle2D(0, 0, 1920, 1080));
        assertFalse(PreferenceSaverF.isReachable(
            new Rectangle2D(-32000, -32000, 800, 600), screens));
        assertFalse(PreferenceSaverF.isReachable(new Rectangle2D(5000, 5000, 800, 600), screens));
    }

    @Test
    void acceptsReachableWindowsAndRejectsTinyOnes() {
        List<Rectangle2D> screens = List.of(new Rectangle2D(0, 0, 1920, 1080));
        assertTrue(PreferenceSaverF.isReachable(new Rectangle2D(100, 100, 800, 600), screens));
        assertFalse(PreferenceSaverF.isReachable(new Rectangle2D(100, 100, 50, 50), screens));
    }
}
