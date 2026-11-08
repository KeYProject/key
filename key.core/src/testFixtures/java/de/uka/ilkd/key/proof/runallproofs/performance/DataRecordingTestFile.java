/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.performance;

import java.io.IOException;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.nparser.KeyAst.ProofScript;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.ProofCollectionSettings;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.TestFile;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.TestProperty;
import de.uka.ilkd.key.prover.impl.ApplyStrategy;

import org.key_project.prover.engine.impl.ApplyStrategyInfo;
import org.key_project.prover.strategy.Strategy;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

class DataRecordingTestFile extends TestFile {
    public final ProfilingDirectories directories;

    public DataRecordingTestFile(TestProperty testProperty, String path,
            ProofCollectionSettings settings) throws IOException {
        super(testProperty, path, settings);
        this.directories = new ProfilingDirectories(settings.runStart);
    }

    @Override
    protected void autoMode(KeYEnvironment<DefaultUserInterfaceControl> env, Proof loadedProof,
            @Nullable ProofScript script) throws Exception {
        // Run KeY prover.
        if (script == null) {
            DataRecordingStrategy strategy = new DataRecordingStrategy(loadedProof, this);
            long begin = System.nanoTime();
            applyStrategy(loadedProof, strategy);
            long end = System.nanoTime();
            strategy.saveCollectedData(end - begin);
        } else {
            // skip executing proof scripts for the time being
        }
    }

    @Override
    protected void reload(boolean verbose, Path proofFile, Proof loadedProof, boolean success) {
        // we skip reloading for these test cases
    }

    private static ApplyStrategyInfo<Goal> applyStrategy(Proof proof,
            Strategy<@NonNull Goal> strategy) {
        proof.setActiveStrategy(strategy);
        return new ApplyStrategy(
            proof.getInitConfig().getProfile().<Goal>getSelectedGoalChooserBuilder()
                    .create())
                .start(proof, proof.openGoals().head());
    }

    public final ProfilingDirectories getProfileDirectories() {
        return directories;
    }
}
