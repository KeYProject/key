/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.proofcollection;

import java.io.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.UUID;

import de.uka.ilkd.key.proof.runallproofs.TestResult;
import de.uka.ilkd.key.settings.PathConfig;
import de.uka.ilkd.key.util.IOForwarder;

import org.key_project.util.java.JavaLauncher;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static org.junit.jupiter.api.Assertions.*;


/**
 * Executes KeY prover for a list of {@link TestFile}s in a separate process.
 *
 * @author Kai Wallisch
 */
public abstract class ForkedTestFileRunner implements Serializable {
    private static final Logger LOGGER = LoggerFactory.getLogger(ForkedTestFileRunner.class);

    private static final long serialVersionUID = 1L;


    /**
     * Builds the JaCoCo agent JVM argument for a forked proof JVM.
     *
     * @param agentJar path to the JaCoCo agent jar, may be {@code null} or blank
     * @param execDir directory for child exec files, may be {@code null} or blank
     * @param uniqueId unique identifier used to name the exec file
     * @return an empty list if either property is missing or blank, otherwise a single
     *         {@code -javaagent} argument
     */
    static List<String> jacocoAgentArgs(@Nullable String agentJar, @Nullable String execDir,
            String uniqueId) {
        if (agentJar == null || agentJar.isBlank() || execDir == null || execDir.isBlank()) {
            return List.of();
        }
        var execFile = Path.of(execDir).resolve("fork-" + uniqueId + ".exec");
        return List.of("-javaagent:" + agentJar + "=destfile=" + execFile + ",append=false");
    }

    /**
     * Builds the rule-coverage JVM arguments for a forked proof JVM.
     *
     * @param dir rule-coverage fragment directory, may be {@code null} or blank
     * @param task task identifier for proof ids, may be {@code null} or blank
     * @return an empty list if either property is missing or blank, otherwise the two
     *         {@code -D} arguments
     */
    public static List<String> ruleCoverageArgs(@Nullable String dir, @Nullable String task) {
        if (dir == null || dir.isBlank() || task == null || task.isBlank()) {
            return List.of();
        }
        return List.of("-Dkey.ruleCoverage.dir=" + dir, "-Dkey.ruleCoverage.task=" + task);
    }

    private static Path getLocationOfSerializedTestFiles(Path tempDirectory) {
        return Paths.get(tempDirectory.toString(), "TestFiles.serialized");
    }

    private static Path getLocationOfSerializedException(Path tempDirectory) {
        return Paths.get(tempDirectory.toString(), "Exception.serialized");
    }

    private static Path getLocationOfSerializedTestResults(Path tempDirectory) {
        return Paths.get(tempDirectory.toString(), "TestResults.serialized");
    }

    /*
     * Converts a {@link Serializable} object into a byte array and stores it in a file at given
     * location.
     */
    private static void writeSerializedObject(Path path, Serializable s) throws IOException {

        try (ObjectOutputStream objectOutputStream =
            new ObjectOutputStream(Files.newOutputStream(path))) {
            objectOutputStream.writeObject(s);
        }
    }

    /**
     * Converts contents of a file back into an object.
     */
    private static <S> S readSerializedObject(Path path, Class<S> type)
            throws IOException, ClassNotFoundException {
        try (ObjectInputStream objectInputStream =
            new ObjectInputStream(Files.newInputStream(path))) {
            Object result = objectInputStream.readObject();
            return type.cast(result);
        }
    }

    /**
     * Process a single {@link TestFile} in a separate subprocess.
     */
    public static TestResult processTestFile(TestFile testFile, Path pathToTempDir)
            throws Exception {
        List<TestFile> files = List.of(testFile);
        return processTestFiles(files, pathToTempDir).get(0);
    }

    /**
     * Builds the command line for a forked proof JVM.
     *
     * @param javaExecutable Java executable to launch
     * @param classPath class path passed to the child JVM
     * @param settings proof collection settings controlling memory and debug options
     * @param tempDir temporary directory used for inter-process communication
     * @param uniqueId unique identifier used to name the JaCoCo exec file
     * @return the complete child JVM command
     * @throws IOException if creating the JaCoCo exec directory fails
     */
    static List<String> childJvmCommand(String javaExecutable, String classPath,
            ProofCollectionSettings settings, String tempDir, String uniqueId)
            throws IOException {
        List<String> command = new ArrayList<>();
        command.add(javaExecutable);
        command.add("-classpath");
        command.add(classPath);
        // pass through the value of key.disregardSettings
        command.add("-D" + PathConfig.DISREGARD_SETTINGS_PROPERTY + "="
            + Boolean.getBoolean(PathConfig.DISREGARD_SETTINGS_PROPERTY));
        // Run the forked proofs on the same prover the parent test selected, defaulting
        // to the single-threaded prover. The forked JVM does not see the parent's system
        // properties, so without this it would fall back to the persisted prover-mode
        // preference (whatever the developer last set) and the regression suite could run
        // non-deterministically on the parallel prover.
        command.add("-Dkey.prover.parallel=" + System.getProperty("key.prover.parallel", "false"));
        String parallelThreads = System.getProperty("key.prover.parallel.threads");
        if (parallelThreads != null) {
            command.add("-Dkey.prover.parallel.threads=" + parallelThreads);
        }

        // TODO make sure no injection happens here?
        String forkMemory = settings.getForkMemory();
        if (forkMemory != null) {
            command.add("-Xmx" + forkMemory);
        }

        String jacocoAgentJar = System.getProperty("key.jacoco.agentJar");
        String jacocoExecDir = System.getProperty("key.jacoco.execDir");
        List<String> jacocoArgs = jacocoAgentArgs(jacocoAgentJar, jacocoExecDir, uniqueId);
        if (jacocoExecDir != null && !jacocoExecDir.isBlank() && !jacocoArgs.isEmpty()) {
            Files.createDirectories(Path.of(jacocoExecDir));
            command.addAll(jacocoArgs);
        }

        // Forward rule coverage recording to the child JVM when enabled in the parent.
        command.addAll(ruleCoverageArgs(System.getProperty("key.ruleCoverage.dir"),
            System.getProperty("key.ruleCoverage.task")));

        String debugPort = settings.getForkDebugPort();
        if (debugPort != null) {
            String suspend = "n";
            if (debugPort.startsWith("wait:")) {
                debugPort = debugPort.substring(5);
                suspend = "y";
            }
            int port;
            try {
                port = Integer.parseInt(debugPort);
            } catch (NumberFormatException e) {
                throw new IOException("port number must be a number");
            }
            command.addAll(Arrays.asList("-Xdebug", "-Xnoagent", "-Djava.compiler=NONE",
                "-Xrunjdwp:transport=dt_socket,server=y,suspend=" + suspend + ",address=" + port));
        }

        command.add(ForkedTestFileRunner.class.getName());
        command.add(tempDir);
        return command;
    }

    /**
     * Process a list of {@link TestFile}s in a separate subprocess.
     *
     * @param testFiles files to be tested
     * @param pathToTempDir a path to the temporary data directory
     */
    public static List<TestResult> processTestFiles(List<TestFile> testFiles, Path pathToTempDir)
            throws Exception {
        if (testFiles.isEmpty()) {
            return new ArrayList<>();
        }
        ProofCollectionSettings settings = testFiles.get(0).getSettings();

        writeSerializedObject(getLocationOfSerializedTestFiles(pathToTempDir),
            testFiles.toArray(new TestFile[0]));

        String classPath = java.util.Objects.requireNonNull(
            System.getProperty("java.class.path"), "java.class.path");
        ProcessBuilder pb = new ProcessBuilder(childJvmCommand(JavaLauncher.javaExecutable(),
            classPath, settings, pathToTempDir.toString(), UUID.randomUUID().toString()));

        Process process = pb.start();
        IOForwarder.forward(process);
        process.waitFor();
        assertEquals(0, process.exitValue(),
            "Executed process terminated with non-zero exit value.");

        /*
         * Check if an exception occured and rethrow it if one occured.
         */
        Path exceptionFile = getLocationOfSerializedException(pathToTempDir);
        if (exceptionFile.toFile().exists()) {
            Throwable t = readSerializedObject(exceptionFile, Throwable.class);
            fail("Subprocess returned exception", t);
        }

        /*
         * Read serialized list of test results and return.
         */
        Path testResultsFile = getLocationOfSerializedTestResults(pathToTempDir);
        assertTrue(testResultsFile.toFile().exists(),
            "File containing serialized test results not present.");
        TestResult[] array = readSerializedObject(testResultsFile, TestResult[].class);

        return Arrays.asList(array);
    }

    public static void main(String[] args) throws IOException {
        /*
         * Check for existence of temp dir before entering try-catch block. Throwables occuring in
         * this block are written to temp dir, so its existence needs to be confirmed beforehand.
         */
        Path tempDirectory = Paths.get(args[0]);
        if (!tempDirectory.toFile().exists()) {
            throw new Error("RunAllProofs temporary directory does not exist: " + tempDirectory);
        }

        boolean error = false;
        try {
            TestFile[] testFiles =
                readSerializedObject(getLocationOfSerializedTestFiles(tempDirectory),
                    TestFile[].class);
            installTimeoutWatchdog(testFiles[0].getSettings(), tempDirectory);
            ArrayList<TestResult> testResults = new ArrayList<>();
            for (TestFile testFile : testFiles) {
                try {
                    testResults.add(testFile.runKey());
                } catch (Exception e) {
                    error = true;
                    LOGGER.warn("Run failed", e);
                }
            }
            writeSerializedObject(getLocationOfSerializedTestResults(tempDirectory),
                testResults.toArray(new TestResult[0]));
        } catch (Throwable t) {
            try {
                writeSerializedObject(getLocationOfSerializedException(tempDirectory), t);
            } catch (NotSerializableException e) {
                // There are cases when exceptions refer to objects that cannot be serialized ...
                // then save the stacktrace at least
                Exception subst = new Exception(t.getMessage());
                subst.setStackTrace(t.getStackTrace());
                writeSerializedObject(getLocationOfSerializedException(tempDirectory), subst);
            }
        }

        if (error) {
            fail("Exception during the execution of proofs. See log for more details.");
        }
    }

    /**
     * Launches a timeout-thread acting as a watchdog over this forked instance.
     * <p>
     * If a time is specified in the settings, a fresh daemon thread is started which terminates
     * this instance after the specified time has elapsed.
     * <p>
     * If no timeout has been specified, no thread is launched.
     *
     * @param settings the (non-null) settings to take the timeout from.
     * @param tempDirectory
     */
    private static void installTimeoutWatchdog(ProofCollectionSettings settings,
            final Path tempDirectory) {

        String timeoutString = settings.getForkTimeout();
        if (timeoutString == null) {
            return;
        }

        final boolean verbose = settings.getVerboseOutput();

        final int timeout;
        try {
            timeout = Integer.parseInt(timeoutString);
        } catch (NumberFormatException ex) {
            throw new RuntimeException(
                "The setting forkTimeout requires an integer, not " + timeoutString, ex);
        }

        if (timeout <= 0) {
            throw new RuntimeException(
                "The setting forkTimeout requires a positive integer, not " + timeoutString);
        }

        Thread t = new Thread("Timeout watchdog") {
            @Override
            public void run() {
                try {
                    if (verbose) {
                        LOGGER.info("Timeout watcher launched (" + timeout + " secs.)");
                    }
                    sleep(timeout * 1000L);
                    InterruptedException ex =
                        new InterruptedException("forkTimeout (" + timeout + "sec.) elapsed");
                    writeSerializedObject(getLocationOfSerializedException(tempDirectory), ex);
                    // TODO consider something other than 0 here
                    if (verbose) {
                        LOGGER.info("Process timed out");
                    }
                    System.exit(0);
                } catch (Exception ex) {
                    LOGGER.warn("The watchdog has been interrupted or failed. Timeout cancelled.",
                        ex);
                }
            }
        };
        t.setDaemon(true);
        t.start();
    }

}
