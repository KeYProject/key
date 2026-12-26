/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.performance;

import java.io.File;
import java.util.Objects;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.strategy.JavaCardDLStrategy;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.RuleAppCostCollector;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.RuleAppCost;

import org.jspecify.annotations.NonNull;

/**
 * Modification of {@link JavaCardDLStrategy} so that profiling data gets collected during strategy
 * run.
 */
class DataRecordingStrategy extends JavaCardDLStrategy {

    final FunctionPerformanceData computeCostData;
    final FunctionPerformanceData instantiateAppData;

    final DataRecordingTestFile dataRecordingTestFile;

    DataRecordingStrategy(Proof proof, DataRecordingTestFile dataRecordingTestFile) {
        super(proof, proof.getInitConfig().getSettings().getStrategySettings()
                .getActiveStrategyProperties());
        this.dataRecordingTestFile = dataRecordingTestFile;

        File computeCostDataDir = dataRecordingTestFile.getProfileDirectories().computeCostDataDir;
        computeCostData = new FunctionPerformanceData(computeCostDataDir, dataRecordingTestFile);

        File instantiateAppDataDir =
            dataRecordingTestFile.getProfileDirectories().instantiateAppDataDir;
        instantiateAppData =
            new FunctionPerformanceData(instantiateAppDataDir, dataRecordingTestFile);
    }

    private static StrategyProperties strategyPropertiesOf(Proof proof) {
        ProofSettings settings = Objects.requireNonNull(
            Objects.requireNonNull(proof.getInitConfig(), "init config of the proof")
                    .getSettings(),
            "settings of the init config");
        return settings.getStrategySettings().getActiveStrategyProperties();
    }

    @Override
    public @NonNull RuleAppCost computeCost(
            @NonNull RuleApp app, @NonNull PosInOccurrence pio,
            ProofGoal<?> goal,
            @NonNull MutableState mState) {
        long begin = System.nanoTime();
        RuleAppCost result = super.computeCost(app, pio, goal, mState);
        long end = System.nanoTime();
        computeCostData.addDurationToData(app, (de.uka.ilkd.key.proof.Goal) goal, end - begin);
        return result;
    }

    @Override
    public void instantiateApp(@NonNull RuleApp app, @NonNull PosInOccurrence pio,
            @NonNull Goal goal,
            @NonNull RuleAppCostCollector collector) {
        long begin = System.nanoTime();
        super.instantiateApp(app, pio, goal, collector);
        long end = System.nanoTime();
        instantiateAppData.addDurationToData(app, goal, end - begin);
    }

    void saveCollectedData(long applyStrategyDuration) {
        computeCostData.updateData();
        instantiateAppData.updateData();
        RuleIndependentData.updateData(applyStrategyDuration, this);
    }

}
