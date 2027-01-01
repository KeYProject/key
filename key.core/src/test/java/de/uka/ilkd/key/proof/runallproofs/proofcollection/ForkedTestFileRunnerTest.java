/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.proofcollection;

import java.nio.file.Path;
import java.util.Date;
import java.util.List;

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Verifies the jacoco agent argument and the complete child JVM command built for forked proof
 * JVMs, including agent placement relative to classpath and debug options.
 */
class ForkedTestFileRunnerTest {
    private String previousAgentJar;
    private String previousExecDir;

    @BeforeEach
    void saveProperties() {
        previousAgentJar = System.getProperty("key.jacoco.agentJar");
        previousExecDir = System.getProperty("key.jacoco.execDir");
    }

    @AfterEach
    void restoreProperties() {
        restore("key.jacoco.agentJar", previousAgentJar);
        restore("key.jacoco.execDir", previousExecDir);
    }

    private static void restore(String property, String value) {
        if (value == null) {
            System.clearProperty(property);
        } else {
            System.setProperty(property, value);
        }
    }

    @Test
    void formatsAgentArgumentWithUniqueExecFile() {
        List<String> args = ForkedTestFileRunner.jacocoAgentArgs(
            "/opt/jacocoagent.jar", "/tmp/exec", "run17");
        Path execFile = Path.of("/tmp/exec").resolve("fork-run17.exec");
        assertThat(args).containsExactly(
            "-javaagent:/opt/jacocoagent.jar=destfile=" + execFile + ",append=false");
    }

    @Test
    void noAgentArgumentWithoutBothProperties() {
        assertThat(ForkedTestFileRunner.jacocoAgentArgs(null, "/tmp/exec", "run17")).isEmpty();
        assertThat(ForkedTestFileRunner.jacocoAgentArgs("/opt/jacocoagent.jar", null, "run17"))
                .isEmpty();
        assertThat(ForkedTestFileRunner.jacocoAgentArgs(" ", "/tmp/exec", "run17")).isEmpty();
        assertThat(ForkedTestFileRunner.jacocoAgentArgs("/opt/jacocoagent.jar", " ", "run17"))
                .isEmpty();
    }

    @Test
    void childCommandIncludesAgentBeforeDebugOptions(@TempDir Path tempDir) throws Exception {
        Path execDir = tempDir.resolve("exec");
        System.setProperty("key.jacoco.agentJar", "/opt/jacocoagent.jar");
        System.setProperty("key.jacoco.execDir", execDir.toString());
        ProofCollectionSettings settings = new ProofCollectionSettings(new Date())
                .setForkMemory("512m");
        settings = new ProofCollectionSettings(settings) {
            @Override
            public String getForkDebugPort() {
                return "5005";
            }
        };

        List<String> command = ForkedTestFileRunner.childJvmCommand(
            "java", "cp.jar", settings, "/tmp/child", "run17");

        String expectedAgent = "-javaagent:/opt/jacocoagent.jar=destfile="
            + execDir.resolve("fork-run17.exec") + ",append=false";
        assertThat(command).containsSubsequence("java", "-classpath", "cp.jar", "-Xmx512m",
            expectedAgent, "-Xdebug", "-Xnoagent", "-Djava.compiler=NONE",
            "-Xrunjdwp:transport=dt_socket,server=y,suspend=n,address=5005",
            ForkedTestFileRunner.class.getName(), "/tmp/child");
        assertThat(command).endsWith(ForkedTestFileRunner.class.getName(), "/tmp/child");
        assertThat(execDir).isDirectory();
    }

    @Test
    void childCommandOmitsAgentWhenJacocoPropertiesAbsent(@TempDir Path tempDir)
            throws Exception {
        System.clearProperty("key.jacoco.agentJar");
        System.clearProperty("key.jacoco.execDir");
        ProofCollectionSettings settings = new ProofCollectionSettings(new Date());

        List<String> command = ForkedTestFileRunner.childJvmCommand(
            "java", "cp.jar", settings, "/tmp/child", "run17");

        assertThat(command).startsWith("java", "-classpath", "cp.jar");
        assertThat(command).noneMatch(argument -> argument.startsWith("-javaagent:"));
        assertThat(command).endsWith(ForkedTestFileRunner.class.getName(), "/tmp/child");
        assertThat(tempDir.resolve("exec")).doesNotExist();
    }
}
