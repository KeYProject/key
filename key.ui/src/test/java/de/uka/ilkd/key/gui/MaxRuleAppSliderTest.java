/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import javax.swing.SwingUtilities;

import de.uka.ilkd.key.settings.PathConfig;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.settings.StrategySettings;
import de.uka.ilkd.key.ui.ConsoleUserInterfaceControl;

import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests which changes of the slider change the step limit.
 */
public class MaxRuleAppSliderTest {

    @Test
    void onlyTheUserChangesTheStepLimit() throws Exception {
        Assumptions.assumeTrue(PathConfig.DISREGARD_SETTINGS);
        final StrategySettings settings = ProofSettings.DEFAULT_SETTINGS.getStrategySettings();
        final int previous = settings.getMaxSteps();
        try {
            SwingUtilities.invokeAndWait(() -> {
                final MaxRuleAppSlider slider = new MaxRuleAppSlider(
                    new ConsoleUserInterfaceControl(false).getMediator(), "Steps");

                // the slider has no position for this limit
                settings.setMaxSteps(4321);
                slider.refresh();
                assertEquals(4000, slider.getPos());
                assertEquals(4321, settings.getMaxSteps());

                slider.setValue(slider.getValue() + 1);
                assertEquals(5000, settings.getMaxSteps());
            });
        } finally {
            settings.setMaxSteps(previous);
        }
    }
}
