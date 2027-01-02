/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.StrategySettings;
import de.uka.ilkd.key.strategy.definition.StrategySettingsDefinition;

import org.key_project.logic.Named;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Interface for creating Strategy instances. The strategy name and the name of the strategy factory
 * are assumed to be the same (you have to refactor if you want to change this).
 */
@NullMarked
public interface StrategyFactory extends Named {
    /**
     * Create strategy for a proof.
     *
     * @param proof the Proof a strategy is created for
     * @param strategyProperties the StrategyProperties to customize the strategy
     * @return the newly created strategy
     */
    org.key_project.prover.strategy.Strategy<@NonNull Goal> create(Proof proof,
            StrategyProperties strategyProperties);

    /**
     * Returns the {@link StrategySettingsDefinition} which describes how an user interface has to
     * look like to edit {@link StrategySettings} supported by created {@link JavaStrategy}
     * instances.
     *
     * @return The {@link StrategySettingsDefinition} which describes the user interface.
     */
    @Nullable
    StrategySettingsDefinition getSettingsDefinition();
}
