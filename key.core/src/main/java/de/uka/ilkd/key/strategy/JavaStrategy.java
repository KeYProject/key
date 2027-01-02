/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofSettings;

import org.key_project.prover.strategy.Strategy;


/**
 * Generic interface for evaluating the cost of a RuleApp with regard to a specific strategy
 */
public interface JavaStrategy extends Strategy<Goal> {
    /**
     * Updates the {@link JavaStrategy} for the given {@link Proof} by setting the
     * {@link JavaStrategy}'s
     * {@link StrategyProperties} to the given ones.
     *
     * @param proof The {@link Proof} the strategy of which should be updated.
     * @param p The new {@link StrategyProperties}
     */
    static void updateStrategySettings(Proof proof, StrategyProperties p) {
        final org.key_project.prover.strategy.Strategy<de.uka.ilkd.key.proof.Goal> strategy =
            proof.getActiveStrategy();
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setStrategy(java.util.Objects.requireNonNull(strategy).name());
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings().setActiveStrategyProperties(p);

        updateStrategySettingsOfProof(proof, p);
    }

    /**
     * Sets the {@link StrategyProperties} of the given {@link Proof} only. The default settings
     * keep their values. This is used to replay a proof, whose properties come from the loaded
     * file.
     *
     * @param proof The {@link Proof} the strategy of which should be updated.
     * @param p The new {@link StrategyProperties}
     */
    static void updateStrategySettingsOfProof(Proof proof, StrategyProperties p) {
        final org.key_project.prover.strategy.Strategy<Goal> strategy =
            java.util.Objects.requireNonNull(proof.getActiveStrategy(), "active strategy");
        proof.getSettings().getStrategySettings().setStrategy(strategy.name());
        proof.getSettings().getStrategySettings().setActiveStrategyProperties(p);

        proof.setActiveStrategy(strategy);
    }

}
