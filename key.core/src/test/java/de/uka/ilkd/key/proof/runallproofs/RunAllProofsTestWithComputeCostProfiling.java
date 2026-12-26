/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs;

import java.io.File;
import java.io.IOException;
import java.util.Date;
import java.util.Objects;
import java.util.stream.Stream;

import de.uka.ilkd.key.proof.runallproofs.performance.ProfilingDirectories;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.ProofCollection;

import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.Feature;

import org.junit.jupiter.api.*;

/**
 * Same as {@link RunAllProofsFunctional} but we alter
 * {@link Feature#computeCost(RuleApp, PosInOccurrence, de.uka.ilkd.key.proof.Goal, MutableState)}
 * so that statistical data about that method can be recorded (time duration, number of invocations
 * and potentially other stuff).
 */
@Tag("performance")
@Tag("owntest")
@Tag("slow")
// The fixtures are assigned in @BeforeAll; the Initialization Checker cannot see that lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class RunAllProofsTestWithComputeCostProfiling {
    // assigned by the @TestFactory before any test runs; JUnit lifecycle assignments are
    // invisible to the field initialization analysis
    @SuppressWarnings({ "NullAway", "initialization.static.field.uninitialized" })
    private static ProfilingDirectories directories;
    @SuppressWarnings("initialization.static.field.uninitialized")
    static File plotScript;

    /**
     * Note: This static initialisation block should only be executed once for each
     * {@link RunAllProofsTestWithComputeCostProfiling} run. This can easily be broken since fork
     * mode of runallproofs re-executes static initialisation blocks in each created subprocess. Be
     * aware of that in case you intend to change or move this block.
     */
    static void initDirectories(Date runStart) throws IOException {
        directories = new ProfilingDirectories(runStart);
    }

    @TestFactory
    Stream<DynamicTest> data() throws Exception {
        ProofCollection proofCollection = ProofCollections.automaticJavaDL();
        // TODO weigl parseIndexFile("index/automaticJAVADL.txt", DataRecordingParser::new);
        var statisticsFile =
            Objects.requireNonNull(proofCollection.getSettings().getStatisticsFile(),
                "statistics file");
        statisticsFile.setUp();
        initDirectories(proofCollection.getSettings().runStart);
        return RunAllProofsTest.data(proofCollection);
    }


    @BeforeAll
    public static void initPlotScriptLocation() {
        plotScript = new File("../scripts/tools/runAllProofs_createPerformancePlots/plot2png.sh");
        if (!plotScript.exists()) {
            throw new RuntimeException("Error: Script for plot creation not found!");
        }
    }

    @AfterAll
    public static void createPlots() throws IOException {
        createPlots(directories.computeCostDataDir);
        createPlots(directories.instantiateAppDataDir);
    }

    public static void createPlots(File dataDir) throws IOException {
        for (File ruleData : Objects.requireNonNull(dataDir.listFiles())) {
            String ruleName = ruleData.getAbsolutePath();
            // /.../rulename.data -> /.../rulename [remove file ending]
            ruleName = ruleName.substring(0, ruleName.length() - 5);

            // gnuplot -e "ruledatalocation=' /.../rulename'" plot2png.sh
            System.out.println("Plotting data for rule: " + ruleData.getName().split(".data")[0]);
            ProcessBuilder pb = new ProcessBuilder("gnuplot", "-e",
                "ruledatalocation='" + ruleName + "'", plotScript.getAbsolutePath());
            pb.inheritIO();
            try {
                pb.start().waitFor();
            } catch (InterruptedException e) {
                System.out.println("InterruptedException: " + e.getMessage());
            }
        }
    }
}
