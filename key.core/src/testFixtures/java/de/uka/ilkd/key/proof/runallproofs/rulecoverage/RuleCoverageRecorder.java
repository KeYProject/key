/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;
import java.util.TreeMap;
import java.util.UUID;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.rule.BuiltInRule;
import de.uka.ilkd.key.rule.Taclet;

import org.jspecify.annotations.NullMarked;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Records a rule-coverage fragment for a proof when enabled via system properties.
 * <p>
 * Recording is opt-in: {@link #DIR_PROPERTY} selects the output directory and
 * {@link #TASK_PROPERTY} identifies the Gradle task for the proof id. IO and runtime failures are
 * logged and never fail the proof run.
 */
@NullMarked
public final class RuleCoverageRecorder {
    /** System property selecting the fragment output directory. */
    public static final String DIR_PROPERTY = "key.ruleCoverage.dir";
    /** System property identifying the task that runs the proof. */
    public static final String TASK_PROPERTY = "key.ruleCoverage.task";

    private static final Logger LOGGER = LoggerFactory.getLogger(RuleCoverageRecorder.class);

    private RuleCoverageRecorder() {
    }

    /**
     * Returns whether rule coverage recording is enabled.
     *
     * @return {@code true} if {@link #DIR_PROPERTY} is set to a non-blank value
     */
    public static boolean isEnabled() {
        String dir = System.getProperty(DIR_PROPERTY);
        return dir != null && !dir.isBlank();
    }

    /**
     * Records a fragment for the given proof if recording is enabled. Never throws on recording
     * errors.
     *
     * @param proof the finished proof
     * @param keyFile the key file that was proved
     */
    public static void record(Proof proof, Path keyFile) {
        String dir = System.getProperty(DIR_PROPERTY);
        if (dir == null || dir.isBlank()) {
            return;
        }
        String task = System.getProperty(TASK_PROPERTY);
        if (task == null || task.isBlank()) {
            task = "unknown";
        }
        try {
            Path fragmentDir = Path.of(dir);
            Map<String, Integer> counts = ProofRuleScanner.countAppliedRules(proof);
            Map<String, RuleDefinition> universe = new TreeMap<>();
            InitConfig initConfig = proof.getInitConfig();
            if (initConfig != null) {
                Services services = proof.getServices();
                for (Taclet taclet : initConfig.getTaclets()) {
                    RuleId id = RuleId.taclet(taclet.name().toString(),
                        services.getNamespaces().docs().findOrigin(taclet));
                    universe.put(id.key(), RuleDefinition.from(id));
                }
                for (BuiltInRule rule : initConfig.builtInRules()) {
                    RuleId id = RuleId.builtIn(rule.name().toString());
                    universe.put(id.key(), RuleDefinition.from(id));
                }
            }
            RuleCoverageFragment fragment =
                new RuleCoverageFragment(proofId(task, keyFile), counts, universe);
            Files.createDirectories(fragmentDir);
            RuleCoverageJson.write(fragmentDir.resolve(UUID.randomUUID() + ".json"), fragment);
        } catch (IOException | RuntimeException e) {
            LOGGER.warn("Failed to record rule coverage fragment for {} in {}", keyFile, dir, e);
        }
    }

    private static String proofId(String task, Path keyFile) {
        String absolute = keyFile.toAbsolutePath().normalize().toString().replace('\\', '/');
        String relative = absolute;
        int examples = absolute.lastIndexOf("examples/");
        if (examples >= 0) {
            relative = absolute.substring(examples);
        }
        return task + ":" + relative;
    }
}
