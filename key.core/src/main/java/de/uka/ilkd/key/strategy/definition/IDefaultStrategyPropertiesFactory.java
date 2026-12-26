/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.definition;

import de.uka.ilkd.key.strategy.JavaStrategy;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.jspecify.annotations.NullMarked;

/**
 * Instances of this factory are used to create default {@link StrategyProperties} used by a
 * {@link JavaStrategy} defined via its {@link StrategySettingsDefinition}.
 *
 * @author Martin Hentschel
 */
@NullMarked
public interface IDefaultStrategyPropertiesFactory {
    /**
     * The default implementation.
     */
    IDefaultStrategyPropertiesFactory DEFAULT_FACTORY =
        StrategyProperties::new;

    /**
     * Creates new default {@link StrategyProperties}.
     *
     * @return The new default {@link StrategyProperties}.
     */
    StrategyProperties createDefaultStrategyProperties();
}
