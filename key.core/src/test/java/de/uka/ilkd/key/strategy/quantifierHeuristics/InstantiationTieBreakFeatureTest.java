/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.strategy.costbased.feature.Feature;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Regression tests for the quantifier instantiation tie-break feature selection.
 */
class InstantiationTieBreakFeatureTest {

    /**
     * The classic trigger option selects no tie-break; constructing the feature must not require a
     * non-null strategy.
     */
    @Test
    // the classic option does not use the projection, so the test passes a null one on purpose
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    void classicTriggerOptionCreatesFeature() {
        Feature feature = assertDoesNotThrow(
            () -> InstantiationTieBreakFeature.create(null, StrategyProperties.TRIGGERS_CLASSIC));
        assertNotNull(feature);
    }
}
