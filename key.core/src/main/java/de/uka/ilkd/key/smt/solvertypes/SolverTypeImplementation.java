/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt.solvertypes;

import java.io.File;
import java.lang.reflect.InvocationTargetException;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.Objects;
import java.util.regex.Pattern;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.smt.*;
import de.uka.ilkd.key.smt.communication.AbstractSolverSocket;
import de.uka.ilkd.key.smt.communication.Z3Socket;
import de.uka.ilkd.key.smt.newsmt2.ModularSMTLib2Translator;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Final SolverType implementation that uses building blocks for the various methods. This can be
 * used to modify a ModifiableSolverType object using .props files only, for example (see
 * {@link SolverPropertiesLoader}).
 *
 * The building blocks that can be modified on creation are: - The various String parameters such as
 * default command, params and the name - The solver type's default timeout - The message delimiters
 * used by solver processes of the created solver type - The {@link AbstractSolverSocket} used to
 * interpret messages by solver processes of the created type - The {@link SMTTranslator} used to
 * translate messages for processes of the created solver type - The
 * {@link de.uka.ilkd.key.smt.newsmt2.SMTHandler}s used by the translator (if
 * {@link ModularSMTLib2Translator} is used) - The preamble file used for translations for the
 * solver type
 *
 * @author Alicia Appelhagen
 */
@NullMarked
public final class SolverTypeImplementation implements SolverType {

    private static final Logger LOGGER = LoggerFactory.getLogger(SolverTypeImplementation.class);

    /*
     * The default values of this solver type object, final and private as they should not be
     * changed after creation.
     */

    /**
     * The name of this solver type.
     */
    private final String name;

    /**
     * Arbitrary information for this solver type, shown in the type's settings dialog.
     */
    private final String info;

    /**
     * The default parameters for starting a solver process with this solver type.
     */
    private final String defaultParams;

    /**
     * The default command for starting a solver process with this solver type.
     */
    private final String defaultCommand;

    /**
     * The parameter used to get the version of a solver of this type.
     */
    private final String versionParameter;

    /**
     * The minimum version a solver of this type needs to have to be declared as supported by KeY.
     */
    private final String minimumSupportedVersion;

    /**
     * The default timeout for solver processes of this type.
     */
    private final long defaultTimeout;

    /**
     * The message delimiters used to separate messages in the stdout of processes of this type.
     */
    private final String[] delimiters;

    /*
     * The current command line parameters, timeout and command to be used instead of the default
     * values, changeable.
     */

    /**
     * The current parameters for starting processes of this type.
     */
    private String params;

    /**
     * The current command for starting processes of this type.
     */
    private String command;

    /**
     * The current timeout of processes of this type.
     */
    private long timeout;

    /*
     * Booleans signalling whether the support/installation of the created solver type as an actual
     * program has been checked.
     */

    /**
     * Has the support of the solver version of solvers(/solver processes) of this type already been
     * checked?
     */
    private boolean supportHasBeenChecked = false;

    /**
     * Is the version of solvers(/solver processes) of this type supported?
     */
    private boolean isSupportedVersion = false;

    /**
     * Has this solver type already been checked for installation?
     */
    private boolean installWasChecked = false;

    /**
     * True iff the current command is a file.
     */
    private boolean isInstalled = false;

    /**
     * The versionParameter of the solver type at hand, returned by the actual program using the
     * {@link #versionParameter} cmd parameter.
     */
    private @Nullable String installedVersion;

    /**
     * The names of the {@link de.uka.ilkd.key.smt.newsmt2.SMTHandler}s to be used by the
     * {@link SMTTranslator} that is created with {@link #createTranslator()}.
     */
    private final String[] handlerNames;

    /**
     * Arbitrary options for the {@link de.uka.ilkd.key.smt.newsmt2.SMTHandler}s used by this solver
     * type's {@link #translator} (only takes effect for {@link ModularSMTLib2Translator}).
     */
    private final String[] handlerOptions;

    /**
     * The class of the {@link AbstractSolverSocket} to be created
     * with {@link #getSocket(ModelExtractor)}.
     */
    private final Class<?> solverSocketClass;

    /**
     * The class of the {@link SMTTranslator} to be created with {@link #createTranslator()}.
     */
    private final Class<?> translatorClass;

    /**
     * The preamble String for the created {@link SMTTranslator}, may be null.
     */
    private final @Nullable String preamble;

    /**
     * Used for creation of new sockets as well as modifying problem Strings. Should not be returned
     * to outside classes.
     */
    private final AbstractSolverSocket solverSocket;

    /**
     * The SMTTranslator used to translate problems for this solver type.
     */
    private final SMTTranslator translator;

    /**
     * Instantiate the solver type object with all its default values. The changeable values such as
     * {@link #command} and {@link #params} are initially the same as their default values.
     *
     * @param name the name, e.g. "Z3"
     * @param info some information about the solver type
     * @param defaultParams the default command line PARAMETERS used to start the actual solver
     *        program
     * @param defaultCommand the default command line COMMAND used to start the actual solver
     *        program
     * @param versionParameter the command line parameter used to get the versionParameter of the
     *        actual solver program
     * @param minimumSupportedVersion the minimum supported versionParameter of the solver type at
     *        hand
     * @param defaultTimeout the default solver timeout for SMT processes using this solver type
     * @param delimiters the message delimiters used by the actual solver program
     * @param translatorClass the {@link SMTTranslator} class used by this solver type
     * @param handlerNames the names of the {@link de.uka.ilkd.key.smt.newsmt2.SMTHandler}s to be
     *        used by the {@link SMTTranslator} created by this solver type
     * @param handlerOptions arbitrary String options used by the SMTHandlers
     * @param solverSocketClass the {@link AbstractSolverSocket}
     *        class used by the solver type at hand
     * @param preamble the preamble String for the created {@link SMTTranslator}, may be null
     */
    // the constructor only calls helper methods that fill its own caches; the EISOP
    // initialization check cannot model them, so the calls are suppressed
    @SuppressWarnings({ "initialization.method.invocation.invalid" })
    public SolverTypeImplementation(String name, String info, String defaultParams,
            String defaultCommand, String versionParameter, String minimumSupportedVersion,
            long defaultTimeout, String[] delimiters, Class<?> translatorClass,
            String[] handlerNames, String[] handlerOptions, Class<?> solverSocketClass,
            @Nullable String preamble) {
        this.name = name;
        this.info = info;
        this.defaultParams = defaultParams;
        params = defaultParams;
        this.defaultCommand = defaultCommand;
        command = defaultCommand;
        this.defaultTimeout = defaultTimeout;
        this.minimumSupportedVersion = minimumSupportedVersion;
        timeout = defaultTimeout;
        this.delimiters = delimiters;
        this.versionParameter = versionParameter;
        this.translatorClass = translatorClass;
        // copy the array so that it cannot accidentally be manipulated from the outside
        this.handlerNames = Arrays.copyOf(handlerNames, handlerNames.length);
        this.handlerOptions = Arrays.copyOf(handlerOptions, handlerOptions.length);
        this.solverSocketClass = solverSocketClass;
        this.preamble = preamble;
        this.translator = makeTranslator();
        this.solverSocket = makeSocket();
    }

    // reflection accepts null arguments (the socket takes no model extractor at construction)
    @SuppressWarnings("argument.type.incompatible")
    private AbstractSolverSocket makeSocket() {
        try {
            return (AbstractSolverSocket) solverSocketClass
                    .getDeclaredConstructor(String.class, ModelExtractor.class)
                    .newInstance(name, null);
        } catch (NoSuchMethodException | IllegalArgumentException | ClassCastException
                | InstantiationException | IllegalAccessException | InvocationTargetException e) {
            LOGGER.warn(String.format(
                "Using default Z3Socket for solver communication due to exception:%s%s",
                System.lineSeparator(), e.getMessage()));
            return new Z3Socket(name, null);
        }
    }

    // reflection accepts a null preamble; the translator falls back to its default
    @SuppressWarnings("argument.type.incompatible")
    private SMTTranslator makeTranslator() {
        try {
            return (SMTTranslator) translatorClass
                    .getDeclaredConstructor(String[].class, String[].class, String.class)
                    .newInstance(handlerNames, handlerOptions, preamble);
        } catch (NoSuchMethodException | IllegalArgumentException | ClassCastException
                | InstantiationException | IllegalAccessException | InvocationTargetException e) {
            LOGGER.warn(
                String.format("Using default ModularSMTLib2Translator for SMT translation due to"
                    + " exception: %n %s", e.getMessage()));
            return new ModularSMTLib2Translator();
        }
    }

    /**
     * Returns false whenever cmd is null or empty, otherwise if the command is an absolute path
     * it is checked, if not the environment variables are checked
     * for the command whether there is a file with the command's name in any of those paths.
     * If all of these fail, the cmd is also not installed.
     *
     * @param cmd the command whose existence will be checked
     * @return true iff the command is a non-empty String and a file with the command's name or with
     *         the command as pathname can be found in the file system.
     */
    public static boolean isInstalled(@Nullable String cmd) {

        if (cmd == null || cmd.isEmpty()) {
            return false;
        }
        try {
            Path cmdPath = Paths.get(cmd);
            if (cmdPath.isAbsolute()) {
                return checkPath(cmdPath);
            }
            return checkEnvVariable(cmd + getOSDefaultExtension());

        } catch (InvalidPathException e) {
            return false;
        }
    }

    private static boolean checkPath(Path path) {
        return Files.exists(path) && Files.isExecutable(path);
    }

    private static boolean checkEnvVariable(String cmd) {
        String path = Objects.requireNonNull(System.getenv("PATH"), "no PATH variable");
        String[] paths = path.split(File.pathSeparator);
        for (String parent : paths) {
            Path parentPath = Paths.get(parent);
            Path childPath = Paths.get(cmd);
            Path completePath = parentPath.resolve(childPath);
            if (checkPath(completePath)) {
                return true;
            }
        }

        return false;
    }



    private static String getOSDefaultExtension() {
        final String windowsDefaultExt = ".exe";
        final String linuxDefaultExt = "";
        final String maxDefaultExt = "";

        if (osIsWindows()) {
            return windowsDefaultExt;
        }

        if (osIsLinux()) {
            return linuxDefaultExt;
        }
        return maxDefaultExt;
    }

    private static String getOperatingSystem() {
        return System.getProperty("os.name");
    }

    private static boolean osIsWindows() {
        return getOperatingSystem().startsWith("Windows");
    }

    private static boolean osIsLinux() {
        return getOperatingSystem().startsWith("Linux");
    }

    @Override
    public SMTSolver createSolver(SMTProblem problem, SolverListener listener, Services services) {
        return new SMTSolverImplementation(problem, listener, services, this);
    }

    @Override
    public String getName() {
        return name;
    }

    @Override
    public boolean isInstalled(boolean recheck) {
        if (recheck || !installWasChecked) {

            String cmd = getSolverCommand();

            isInstalled = isInstalled(cmd);
            if (isInstalled) {
                installWasChecked = true;
            }

        }
        return isInstalled;
    }

    @Override
    public String getInfo() {
        return info;
    }

    @Override
    public String getSolverParameters() {
        return params;
    }

    @Override
    public void setSolverParameters(String s) {
        params = s;
    }

    @Override
    public String getDefaultSolverParameters() {
        return defaultParams;
    }

    @Override
    public String getSolverCommand() {
        return command;
    }

    @Override
    public void setSolverCommand(String s) {
        command = s;
    }

    @Override
    public String getDefaultSolverCommand() {
        return defaultCommand;
    }

    @Override
    public long getSolverTimeout() {
        return timeout;
    }

    @Override
    public void setSolverTimeout(long timeout) {
        this.timeout = timeout;
    }

    @Override
    public long getDefaultSolverTimeout() {
        return defaultTimeout;
    }

    @Override
    public SMTTranslator createTranslator() {
        return translator;
    }

    @Override
    public String[] getDelimiters() {
        // Copy the delimiters array so that it cannot accidentally be manipulated from the outside.
        return Arrays.copyOf(delimiters, delimiters.length);
    }

    @Override
    public String modifyProblem(String problem) {
        return solverSocket.modifyProblem(problem);
    }

    @Override
    public String getVersionParameter() {
        return versionParameter;
    }

    @Override
    public String getMinimumSupportedVersion() {
        return minimumSupportedVersion;
    }

    @Override
    public @Nullable String getInstalledVersion() {
        return installedVersion;
    }

    @Override
    public @Nullable String getRawVersion() {
        // Don't let the version String be empty because that will lead to the solver run
        if (isInstalled(true)) {
            String version =
                VersionChecker.INSTANCE.getVersionFor(getSolverCommand(), getVersionParameter());
            if (version == null) {
                version = "unknown version";
            }
            return version;
        } else {
            return null;
        }
    }

    @Override
    public boolean isSupportedVersion() {
        if (!supportHasBeenChecked) {
            checkForSupport();
        }
        return isSupportedVersion;
    }

    /**
     * Note that the actual version is only compared to the minimum version lexicographically. This
     * is a temporary solution as it may lead to weird behaviour, for example shorter Strings will
     * be before longer Strings and 1.14.1 will be before 1.8.10 even though they have the same
     * length.
     *
     * If that lexicographical comparison is not possible, you may have to modify the
     * SolverTypeImplementation class and change SolverPropertiesLoader accordingly.
     *
     * TODO Find better solution
     */
    @Override
    public boolean checkForSupport() {
        if (!isInstalled) {
            return false;
        }
        supportHasBeenChecked = true;
        installedVersion = getRawVersion();
        if (installedVersion == null) {
            installedVersion = "";
            isSupportedVersion = false;
            return false;
        }
        isSupportedVersion = isAtLeast(installedVersion, getMinimumSupportedVersion());
        return isSupportedVersion;
    }

    /**
     * Decides whether {@code installed} denotes a version that is at least {@code minimum}.
     * <p>
     * Both strings may carry surrounding text (e.g. {@code "Z3 version 4.13.0 - 64 bit"}); the
     * first dotted numeric token of each is extracted and compared component by component
     * numerically. This avoids the pitfalls of the previous purely lexicographic comparison, under
     * which e.g. {@code "4.13.0"} sorted before {@code "4.4.1"}. If no numeric version can be
     * extracted from either side, we fall back to the lexicographic comparison so behaviour does
     * not silently change for solvers with non-numeric version strings.
     *
     * @param installed the raw version string reported by the solver
     * @param minimum the configured minimum supported version (may be empty for "no constraint")
     * @return true iff {@code installed} is greater than or equal to {@code minimum}
     */
    static boolean isAtLeast(String installed, String minimum) {
        if (minimum == null || minimum.isBlank()) {
            return true;
        }
        int[] iv = extractVersion(installed);
        int[] mv = extractVersion(minimum);
        if (iv == null || mv == null) {
            // Cannot parse a numeric version from one of the sides: keep the old behaviour.
            return installed.compareTo(minimum) >= 0;
        }
        for (int i = 0; i < Math.max(iv.length, mv.length); i++) {
            int a = i < iv.length ? iv[i] : 0;
            int b = i < mv.length ? mv[i] : 0;
            if (a != b) {
                return a > b;
            }
        }
        return true;
    }

    /**
     * Extracts the first dotted numeric token (e.g. {@code 4.13.0}) from the given string and
     * returns its components, or {@code null} if the string contains no such token.
     */
    private static int @Nullable [] extractVersion(String s) {
        var matcher = VERSION_PATTERN.matcher(s);
        if (!matcher.find()) {
            return null;
        }
        String[] parts = Objects.requireNonNull(matcher.group(1), "version").split("\\.");
        int[] result = new int[parts.length];
        for (int i = 0; i < parts.length; i++) {
            try {
                result[i] = Integer.parseInt(parts[i]);
            } catch (NumberFormatException e) {
                return null;
            }
        }
        return result;
    }

    private static final Pattern VERSION_PATTERN = Pattern.compile("(\\d+(?:\\.\\d+)*)");

    @Override
    public boolean supportHasBeenChecked() {
        return supportHasBeenChecked;
    }

    @Override
    public @NonNull AbstractSolverSocket getSocket(@Nullable ModelExtractor query) {
        AbstractSolverSocket socket = solverSocket.copy();
        socket.setQuery(query);
        return socket;
    }

}
