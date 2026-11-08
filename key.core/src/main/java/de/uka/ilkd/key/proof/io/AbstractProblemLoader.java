/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.io;

import java.io.FileNotFoundException;
import java.io.IOException;
import java.nio.file.*;
import java.util.*;
import java.util.function.Consumer;
import java.util.stream.Stream;
import java.util.zip.ZipFile;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.nparser.JavaKeYLexer;
import de.uka.ilkd.key.nparser.KeyAst.ProofScript;
import de.uka.ilkd.key.nparser.ParsingFacade;
import de.uka.ilkd.key.nparser.ProofScriptEntry;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.init.*;
import de.uka.ilkd.key.proof.init.IPersistablePO.LoadedPOContainer;
import de.uka.ilkd.key.proof.init.loader.ProofObligationLoader;
import de.uka.ilkd.key.proof.io.consistency.DiskFileRepo;
import de.uka.ilkd.key.proof.io.consistency.FileRepo;
import de.uka.ilkd.key.proof.io.consistency.SimpleFileRepo;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.SLEnvInput;
import de.uka.ilkd.key.speclang.njml.JmlFacade;
import de.uka.ilkd.key.strategy.JavaStrategy;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.PerfScope;

import org.key_project.util.collection.Pair;
import org.key_project.util.java.IOUtil;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * <p>
 * This class provides the basic functionality to load something in KeY. The loading process is done
 * in the current {@link Thread} and no user interaction is required.
 * </p>
 * <p>
 * The basic usage of this class is to be subclasses by a problem loader like
 * {@link SingleThreadProblemLoader} which should load the file configured by the constructor's
 * arguments. The next step is to call {@link #load()} which does the loading process and tries to
 * instantiate a proof and to apply rules again if possible. The result of the loading process is
 * available via the getter methods.
 * </p>
 *
 * @author Martin Hentschel
 */
@NullMarked
public abstract class AbstractProblemLoader {
    private static final Logger LOGGER = LoggerFactory.getLogger(AbstractProblemLoader.class);

    /**
     * If set to true, only the given Java file will be parsed and loaded.
     *
     * @see EnvInput#isIgnoreOtherJavaFiles()
     */
    private boolean loadSingleJavaFile = false;
    private @Nullable Configuration additionalProfileOptions;

    /**
     * The file or folder to load.
     */
    private Path file;

    /**
     * The filename of the proof in the zipped file (null if file is not a proof bundle).
     */
    private Path proofFilename;

    /**
     * The optional class path entries to use.
     */
    private List<Path> classPath;

    /**
     * An optional boot class path.
     */
    private Path bootClassPath;

    /**
     * The global includes to use.
     */
    private List<Path> includes;

    /**
     * The {@link ProblemLoaderControl} to use.
     */
    private final ProblemLoaderControl control;

    /**
     * The {@link Profile} to use for new {@link Proof}s.
     */
    private @Nullable Profile profileOfNewProofs;

    /**
     * {@code true} {@link #profileOfNewProofs} will be used as {@link Profile} of new proofs,
     * {@code false} the {@link Profile} specified by the problem file will be used for new proofs
     * (with the default profile as fallback if the file specifies none).
     */
    private boolean forceNewProfileOfNewProofs;

    /**
     * {@code true} to call {@link ProblemLoaderControl#selectProofObligation(InitConfig)} if no
     * {@link Proof} is defined by the loaded proof or {@code false} otherwise which still allows to
     * work with the loaded {@link InitConfig}.
     */
    private final boolean askUiToSelectAProofObligationIfNotDefinedByLoadedFile;

    /**
     * Some optional additional {@link Properties} for the PO.
     */
    private final Properties poPropertiesToForce;

    /**
     * The instantiated {@link EnvInput} which describes the file to load.
     */
    private @Nullable EnvInput envInput;

    /**
     * The instantiated {@link ProblemInitializer} used during the loading process.
     */
    private @Nullable ProblemInitializer problemInitializer;

    /**
     * The instantiated {@link InitConfig} which provides access to the loaded source elements and
     * specifications.
     */
    private @Nullable InitConfig initConfig;

    /**
     * The instantiate proof or {@code null} if no proof was instantiated during loading process.
     */
    private @Nullable Proof proof;

    /**
     * The {@link ReplayResult} if available or {@code null} otherwise.
     */
    private @Nullable ReplayResult result;

    /**
     * Whether warnings (generated when loading the proof) should be ignored
     * and not shown to the user.
     */
    private boolean ignoreWarnings = false;

    // format: (expected, found)
    /**
     * Maps internal error codes of the parser to human readable strings. The integers refer to the
     * common MismatchedTokenExceptions, where one token is expected and another is found. Both are
     * usually only referred to by their internal code.
     */
    private static final Map<Pair<Integer, Integer>, String> mismatchErrors = new HashMap<>();
    private static final Map<Integer, String> missedErrors = new HashMap<>();

    static {
        mismatchErrors.put(new Pair<>(JavaKeYLexer.SEMI, JavaKeYLexer.COMMA),
            "there may be only one declaration per line");

        missedErrors.put(JavaKeYLexer.RPAREN, "closing parenthesis");
        missedErrors.put(JavaKeYLexer.RBRACE, "closing brace");
        missedErrors.put(JavaKeYLexer.SEMI, "semicolon");
    }

    /**
     * Constructor.
     *
     * @param file The file or folder to load.
     * @param classPath The optional class path entries to use.
     * @param bootClassPath An optional boot class path.
     * @param includes Optional includes to consider.
     * @param profileOfNewProofs The {@link Profile} to use for new {@link Proof}s.
     * @param forceNewProfileOfNewProofs {@code} true {@link #profileOfNewProofs} will be used as
     *        {@link Profile} of new proofs, {@code false} {@link Profile} specified by problem file
     *        will be used for new proofs.
     * @param control The {@link ProblemLoaderControl} to use.
     * @param askUiToSelectAProofObligationIfNotDefinedByLoadedFile {@code true} to call
     *        {@link ProblemLoaderControl#selectProofObligation(InitConfig)} if no {@link Proof} is
     *        defined by the loaded proof or {@code false} otherwise which still allows to work with
     *        the loaded {@link InitConfig}.
     *        <p>
     *        The proof file path is optional and bound later via {@link #setProofFilename(Path)};
     *        call sites guard the unset state, which the initialization check cannot express, so
     *        the difference is suppressed with a scoped key. The profile registration ({@link
     *        #setProfileOfNewProofs}) likewise operates on {@code this} while the receiver is
     *        still under initialization, but is safe because the field it writes is only read
     *        after construction, also suppressed.
     */
    @SuppressWarnings({ "NullAway", "nullness:initialization.fields.uninitialized",
        "nullness:method.invocation.invalid" })
    protected AbstractProblemLoader(Path file, List<Path> classPath, Path bootClassPath,
            List<Path> includes, @Nullable Profile profileOfNewProofs,
            boolean forceNewProfileOfNewProofs,
            ProblemLoaderControl control,
            boolean askUiToSelectAProofObligationIfNotDefinedByLoadedFile,
            Properties poPropertiesToForce) {
        this.file = file;
        this.classPath = classPath;
        this.bootClassPath = bootClassPath;
        this.control = control;
        setProfileOfNewProofs(profileOfNewProofs);
        this.forceNewProfileOfNewProofs = forceNewProfileOfNewProofs;
        this.askUiToSelectAProofObligationIfNotDefinedByLoadedFile =
            askUiToSelectAProofObligationIfNotDefinedByLoadedFile;
        this.poPropertiesToForce = poPropertiesToForce;
        this.includes = includes;
    }

    public void setFile(Path file) {
        this.file = file;
    }

    /**
     * Sets the optional class path entries to use.
     * <p>
     * A {@code null} value is legitimate and denotes an absent class path; the value is only
     * forwarded as-is when the environment input is constructed. The field keeps its non-null type
     * so the assignment is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible" })
    public void setClassPath(@Nullable List<Path> classPath) {
        this.classPath = classPath;
    }

    /**
     * Sets the optional boot class path.
     * <p>
     * A {@code null} value is legitimate and denotes an absent boot class path; the value is only
     * forwarded as-is when the environment input is constructed. The field keeps its non-null type
     * so the assignment is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible" })
    public void setBootClassPath(@Nullable Path bootClassPath) {
        this.bootClassPath = bootClassPath;
    }

    /**
     * Sets the global includes.
     * <p>
     * A {@code null} value is legitimate and denotes that no includes are declared; the value is
     * only forwarded as-is when the environment input is constructed. The field keeps its non-null
     * type so the assignment is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible" })
    public void setIncludes(@Nullable List<Path> includes) {
        this.includes = includes;
    }

    public void setProofFilename(Path proofFilename) {
        this.proofFilename = proofFilename;
    }

    public void setEnvInput(EnvInput envInput) {
        this.envInput = envInput;
    }

    public void setProblemInitializer(ProblemInitializer problemInitializer) {
        this.problemInitializer = problemInitializer;
    }

    public void setInitConfig(InitConfig initConfig) {
        this.initConfig = initConfig;
    }

    public void setResult(ReplayResult result) {
        this.result = result;
    }

    public Path getProofFilename() {
        return proofFilename;
    }

    public List<Path> getIncludes() {
        return includes;
    }

    public ProblemLoaderControl getControl() {
        return control;
    }

    public @Nullable Profile getProfileOfNewProofs() {
        return profileOfNewProofs;
    }

    public void setProfileOfNewProofs(@Nullable Profile profileOfNewProofs) {
        this.profileOfNewProofs = profileOfNewProofs;
    }

    public boolean isAskUiToSelectAProofObligationIfNotDefinedByLoadedFile() {
        return askUiToSelectAProofObligationIfNotDefinedByLoadedFile;
    }

    public Properties getPoPropertiesToForce() {
        return poPropertiesToForce;
    }

    public boolean isIgnoreWarnings() {
        return ignoreWarnings;
    }

    protected void setProof(@Nullable Proof proof) {
        this.proof = proof;
    }

    /**
     * Executes the loading process and tries to instantiate a proof and to re-apply rules on it if
     * possible.
     *
     * @throws ProofInputException Occurred Exception.
     * @throws IOException Occurred Exception.
     * @throws ProblemLoaderException Occurred Exception.
     */
    public final void load() throws Exception {
        load(null);
    }

    /**
     * Executes the loading process and tries to instantiate a proof and to re-apply rules on it if
     * possible.
     *
     * @param callbackProofLoaded optional callback, called when the proof is loaded but not yet
     *        replayed
     * @throws ProofInputException Occurred Exception.
     * @throws IOException Occurred Exception.
     * @throws ProblemLoaderException Occurred Exception.
     */
    public final void load(@Nullable Consumer<Proof> callbackProofLoaded) throws Exception {
        control.loadingStarted(this);

        loadEnvironment();

        LoadedPOContainer poContainer = createProofObligationContainer();
        ProofAggregate proofList = null;
        try {
            if (poContainer == null) {
                if (askUiToSelectAProofObligationIfNotDefinedByLoadedFile) {
                    // the init config is always set by loadEnvironment() before this point
                    selectAndLoadProof(control, Objects.requireNonNull(initConfig));
                }
            } else {
                proofList = createProof(poContainer);
                loadSelectedProof(poContainer, proofList, callbackProofLoaded);
            }
        } finally {
            control.loadingFinished(this, poContainer, proofList, result);
            // parsing is done; release the ANTLR DFA caches so they are not retained during the
            // (long) proof search. They are a pure cache and rebuild transparently on the next
            // parse.
            ParsingFacade.clearParserCaches();
            JmlFacade.clearCaches();
        }
    }

    /**
     * Loads and initialized the proof environment.
     *
     * @throws ProofInputException Occurred Exception.
     * @throws IOException Occurred Exception.
     * @see AbstractProblemLoader#load()
     *      <p>
     *      The environment load first instantiates the environment, the problem initializer and the
     *      init config and only then inspects their warnings; the dereferences of the corresponding
     *      (nullable) fields are suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected void loadEnvironment() throws ProofInputException, IOException {
        FileRepo fileRepo = createFileRepo();

        long timeBeforeEnv = System.nanoTime();
        LOGGER.info("Loading environment from {}", file);
        envInput = createEnvInput(fileRepo);
        LOGGER.debug("Environment load took {}",
            PerfScope.formatTime(System.nanoTime() - timeBeforeEnv));
        problemInitializer = createProblemInitializer(fileRepo);
        long beforeInitConfig = System.nanoTime();
        LOGGER.info("Creating init config");
        initConfig = createInitConfig();
        initConfig.setFileRepo(fileRepo);
        LOGGER.debug("Init config took {}",
            PerfScope.formatTime(System.nanoTime() - beforeInitConfig));
        if (!problemInitializer.getWarnings().isEmpty() && !ignoreWarnings) {
            control.reportWarnings(problemInitializer.getWarnings());
        }
    }

    /**
     * Asks the user to select a proof obligation and loads it.
     *
     * @param control the ui controller.
     * @param initConfig the proof configuration.
     * @see AbstractProblemLoader#load()
     */
    protected void selectAndLoadProof(ProblemLoaderControl control, InitConfig initConfig) {
        control.selectProofObligation(initConfig);
    }

    /**
     * Loads a proof from the proof list.
     *
     * @param poContainer the container created by {@link #createProofObligationContainer()}.
     * @param proofList the proof list containing the proof to load.
     * @param callbackProofLoaded optional callback, called before the proof is replayed
     * @see AbstractProblemLoader#load()
     */
    protected void loadSelectedProof(LoadedPOContainer poContainer, ProofAggregate proofList,
            @Nullable Consumer<Proof> callbackProofLoaded) {
        // try to replay first proof; the null check and all later uses go through the local `p`,
        // as the checker does not keep the nullness refinement of the (mutable) field across calls
        Proof p = proofList.getProof(poContainer.getProofNum());
        proof = p;

        if (p != null) {
            if (callbackProofLoaded != null) {
                callbackProofLoaded.accept(p);
            }
            OneStepSimplifier.refreshOSS(p);
            result = replayProof(p);
            LOGGER.info("Replay result: {}", result.getStatus());
        }
    }

    /**
     * Creates a new FileRepo (with or without consistency) based on the settings.
     *
     * @return a FileRepo that can be used for proof bundle saving
     * @throws IOException if for some reason the FileRepo can not be created (e.g. temporary
     *         directory can not be created).
     */
    protected FileRepo createFileRepo() throws IOException {
        // create a FileRepo depending on the settings
        boolean consistent = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .isEnsureSourceConsistency();

        if (consistent) {
            return new DiskFileRepo("KeYTmpFileRepo");
        } else {
            return new SimpleFileRepo();
        }
    }

    /**
     * Instantiates the {@link EnvInput} which represents the file to load.
     *
     * @param fileRepo the FileRepo used to ensure consistency between proof and source code
     * @return The created {@link EnvInput}.
     * @throws IOException Occurred Exception.
     *         <p>
     *         The loaded file is a regular file or directory whose file name is never {@code null};
     *         the
     *         dereference of the (nullable) file-name path is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected EnvInput createEnvInput(FileRepo fileRepo) throws IOException {

        final String filename = file.getFileName().toString();

        // set the root directory of the FileRepo (used for resolving paths)
        fileRepo.setBaseDir(file);

        if (filename.endsWith(".java")) {
            // java file, probably enriched by specifications
            SLEnvInput ret;
            if (file.getParent() == null) {
                ret = new SLEnvInput(Paths.get("."), classPath, bootClassPath, profileOfNewProofs,
                    includes);
            } else {
                ret = new SLEnvInput(file.getParent().toAbsolutePath(), classPath,
                    bootClassPath, profileOfNewProofs, includes);
            }
            ret.setJavaFile(file.toAbsolutePath());
            ret.setIgnoreOtherJavaFiles(loadSingleJavaFile);
            return ret;
        } else if (filename.endsWith(".zproof")) { // zipped proof package
            /*
             * TODO: Currently it is not possible to load proof bundles with multiple proofs. This
             * feature is still pending, since the functionality to save multiple proofs in one
             * (consistent!) package is not yet implemented (see ProofManagement tool from 1st
             * HacKeYthon). The current implementation allows the user to pick one of the proofs via
             * a dialog. The user choice is given to the AbstractProblem Loader via the proofName
             * field.
             */
            if (proofFilename == null) { // no proof to load given -> try to determine one
                // create a list of all *.proof files (only top level in bundle)
                List<Path> proofs = new ArrayList<>();
                try (ZipFile bundle = new ZipFile(file.toFile())) {
                    proofs = bundle.stream().filter(e -> !e.isDirectory())
                            .filter(e -> e.getName().endsWith(".proof"))
                            .map(e -> Paths.get(e.getName())).toList();
                    if (!proofs.isEmpty()) {
                        // load first proof found in file
                        proofFilename = proofs.get(0);
                    } else {
                        // no proof found in bundle!
                        throw new IOException("The bundle contains no proof to load!");
                    }
                }
            }

            // we are sure proofFilename is set now:
            // assert proofFilename != null;

            // unzip to a temporary directory
            Path tmpDir = Files.createTempDirectory("KeYunzip");
            IOUtil.extractZip(file, tmpDir);

            // hook for deleting tmpDir + content at program exit
            Runtime.getRuntime().addShutdownHook(new Thread(() -> {
                try (Stream<Path> s = Files.walk(tmpDir)) {
                    // delete the temporary directory with all contained files
                    s.sorted(Comparator.reverseOrder())
                            .forEach(it -> {
                                try {
                                    Files.delete(it);
                                } catch (IOException ignored) {
                                }
                            });
                } catch (IOException e) {
                    // this is called at program exist, so we only print a console message
                    LOGGER.warn("Failed to clean up temp dir", e);
                }
            }));

            // point the FileRepo to the temporary directory
            fileRepo.setBaseDir(tmpDir);

            // create new KeYUserProblemFile pointing to the (unzipped) proof file
            PathMatcher matcher = FileSystems.getDefault().getPathMatcher("glob:**.proof");

            // construct the absolute path to the unzipped proof file
            Path unzippedProof = tmpDir.resolve(proofFilename);

            return new KeYUserProblemFile(unzippedProof.toString(), unzippedProof,
                fileRepo, control, enforcedProfile(), false);
        } else if (filename.endsWith(".key") || filename.endsWith(".proof")
                || filename.endsWith(".proof.gz")) {
            // KeY problem specification or saved proof
            return new KeYUserProblemFile(filename, file, fileRepo, control, enforcedProfile(),
                filename.endsWith(".proof.gz"));
        } else if (Files.isDirectory(file)) {
            // directory containing java sources, probably enriched
            // by specifications
            return new SLEnvInput(file, classPath, bootClassPath, profileOfNewProofs, includes);
        } else {
            if (filename.lastIndexOf('.') != -1) {
                throw new IllegalArgumentException("Unsupported file extension '"
                    + filename.substring(filename.lastIndexOf('.')) + "' of read-in file "
                    + filename + ". Allowed extensions are: .key, .proof, .java or "
                    + "complete directories.");
            } else {
                throw new FileNotFoundException(
                    "File or directory\n\t " + filename + "\n not found.");
            }
        }
    }

    /**
     * Returns the {@link Profile} that overrides any profile declaration of the loaded file, or
     * {@code null} if the file's own {@code \profile} declaration should be respected (see #3713:
     * unconditionally passing {@link #profileOfNewProofs} made the GUI ignore the
     * {@code \profile "java-infflow"} declaration of information flow problem files).
     *
     * @return the enforced {@link Profile} or {@code null}
     */
    private @Nullable Profile enforcedProfile() {
        return forceNewProfileOfNewProofs ? profileOfNewProofs : null;
    }

    /**
     * Instantiates the {@link ProblemInitializer} to use.
     *
     * @param fileRepo the FileRepo used to ensure consistency between proof and source code
     * @return The {@link ProblemInitializer} to use.
     *         <p>
     *         The environment input has been instantiated before the problem initializer is
     *         created; the
     *         dereference of the (nullable) environment-input field is suppressed with a scoped
     *         key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected ProblemInitializer createProblemInitializer(FileRepo fileRepo) {
        @Nullable
        Profile profile = enforcedProfile();
        if (profile == null) {
            profile = envInput.getProfile();
        }
        ProblemInitializer pi = new ProblemInitializer(control, new Services(profile), control);
        pi.setAdditionalProfileOptions(additionalProfileOptions);
        pi.setFileRepo(fileRepo);
        return pi;
    }

    /**
     * Creates the {@link InitConfig}.
     *
     * @return The created {@link InitConfig}.
     * @throws ProofInputException Occurred Exception.
     *         <p>
     *         The problem initializer is always set before the init config is created; the
     *         dereference of
     *         the (nullable) problem-initializer field is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected InitConfig createInitConfig() throws ProofInputException {
        return problemInitializer.prepare(Objects.requireNonNull(envInput));
    }

    /**
     * Creates a {@link LoadedPOContainer} if available which contains the {@link ProofOblInput} for
     * which a {@link Proof} should be instantiated.
     *
     * @return The {@link LoadedPOContainer} or {@code null} if not available.
     * @throws IOException Occurred Exception.
     */
    protected @Nullable LoadedPOContainer createProofObligationContainer() throws Exception {
        final String chooseContract;
        final Configuration proofObligation;

        if (envInput instanceof KeYFile keyFile) {
            chooseContract = keyFile.chooseContract();
            proofObligation = keyFile.getProofObligation();
        } else {
            chooseContract = null;
            proofObligation = null;
        }

        // Instantiate proof obligation
        if (envInput instanceof ProofOblInput && chooseContract == null
                && proofObligation == null) {
            return new LoadedPOContainer((ProofOblInput) envInput);
        } else if (chooseContract != null && !chooseContract.isEmpty()) {
            return loadByChosenContract(chooseContract);
        } else if (proofObligation != null) {
            return loadByProofObligation(proofObligation);
        } else {
            return null;
        }
    }

    private LoadedPOContainer loadByProofObligation(Configuration proofObligation)
            throws Exception {
        // Load proof obligation settings
        proofObligation.set(IPersistablePO.PROPERTY_FILENAME, file.toAbsolutePath().toString());

        if (poPropertiesToForce != null) {
            proofObligation.overwriteWith(proofObligation);
        }

        String poClass = proofObligation.getString(IPersistablePO.PROPERTY_CLASS);
        if (poClass == null || poClass.isEmpty()) {
            throw new IOException("Proof obligation class property \""
                + IPersistablePO.PROPERTY_CLASS + "\" is not defiend or empty.");
        }
        ServiceLoader<ProofObligationLoader> loader =
            ServiceLoader.load(ProofObligationLoader.class);
        for (ProofObligationLoader poloader : loader) {
            if (poloader.handles(poClass)) {
                return poloader.loadFrom(Objects.requireNonNull(initConfig), proofObligation);
            }
        }
        throw new IllegalArgumentException(
            "There is no builder that can build the PO for the id " + poClass);
    }

    /**
     * Looks up the contract with the given name in the loaded init config and instantiates a
     * proof obligation for it.
     *
     * @param chooseContract The name of the contract (possibly with transaction tag) to load.
     * @return The loaded proof obligation container.
     *         <p>
     *         The init config is always set before a contract is looked up; the dereference of the
     *         (nullable) init-config field is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    private LoadedPOContainer loadByChosenContract(String chooseContract) {
        int proofNum = 0;
        String baseContractName;
        int ind = -1;
        for (String tag : FunctionalOperationContractPO.TRANSACTION_TAGS.values()) {
            ind = chooseContract.indexOf("." + tag);
            if (ind > 0) {
                break;
            }
            proofNum++;
        }
        if (ind == -1) {
            baseContractName = chooseContract;
            proofNum = 0;
        } else {
            baseContractName = chooseContract.substring(0, ind);
        }
        final Contract contract = initConfig.getServices().getSpecificationRepository()
                .getContractByName(baseContractName);
        if (contract == null) {
            throw new RuntimeException("Contract not found: " + baseContractName);
        } else {
            return new LoadedPOContainer(
                contract.createProofObl(Objects.requireNonNull(initConfig)), proofNum);
        }
    }

    /**
     * Creates a {@link Proof} for the given {@link LoadedPOContainer} and tries to apply rules
     * again.
     *
     * @param poContainer The {@link LoadedPOContainer} to instantiate a {@link Proof} for.
     * @return The instantiated {@link Proof}.
     * @throws ProofInputException Occurred Exception.
     *         <p>
     *         The problem initializer and the init config are always set before a proof is created
     *         and
     *         registered; the dereferences of the corresponding (nullable) fields are suppressed
     *         with a
     *         scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected ProofAggregate createProof(LoadedPOContainer poContainer) throws ProofInputException {

        ProofAggregate proofList =
            problemInitializer.startProver(Objects.requireNonNull(initConfig),
                poContainer.getProofOblInput());

        for (Proof p : proofList.getProofs()) {
            // register proof
            initConfig.getServices().getSpecificationRepository()
                    .registerProof(poContainer.getProofOblInput(), p);
            initConfig.getFileRepo().registerProof(p);
        }

        return proofList;
    }

    /**
     * Run proof script if it is present in the input data.
     *
     * @return <code>true</code> iff there is a proof script to run
     */
    public boolean hasProofScript() {
        if (envInput instanceof KeYUserProblemFile kupf) {
            return kupf.hasProofScript();
        }
        return false;
    }

    /**
     * Returns a {@link ProofScriptEntry} if {@code \proofscript} is given with the problem.
     * <p>
     * {@link #hasProofScript()} guarantees that the environment input is a
     * {@code KeYUserProblemFile} and thus non-null; the dereference of the (nullable)
     * environment-input field is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    public @Nullable ProofScript getProofScript() {
        if (!hasProofScript()) {
            return null;
        }
        KeYUserProblemFile kupf = (KeYUserProblemFile) envInput;
        return kupf.readProofScript();
    }

    /**
     * Replays the proof script contained in the loaded environment input.
     *
     * @param proof The proof to replay the script for.
     * @return The result of the replay procedure.
     *         <p>
     *         The problem initializer is set before the replay, the environment input is guaranteed
     *         to be
     *         a {@code KeYUserProblemFile}, and the replay result is assigned before it is
     *         inspected; the
     *         dereferences are suppressed with a scoped key. The replay status and the touched
     *         proof node are
     *         convention-non-null read-backs (the OSS strategy value is read from and written back
     *         to the same
     *         properties object, and the proof root is never {@code null} after replay), so passing
     *         their
     *         nullable-typed values into {@code setProperty}/{@code ReplayResult} is the deliberate
     *         fail-fast idiom; those argument errors are suppressed scoped as well.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable",
        "nullness:argument.type.incompatible" })
    private ReplayResult replayProof(Proof proof) {
        String status = "";
        List<Throwable> errors = new LinkedList<>();
        Node lastTouchedNode = proof.root();

        IntermediateProofReplayer replayer = null;
        IntermediatePresentationProofFileParser.Result parserResult = null;
        IntermediateProofReplayer.Result replayResult = null;

        final String ossStatus = (String) proof.getSettings().getStrategySettings()
                .getActiveStrategyProperties().get(StrategyProperties.OSS_OPTIONS_KEY);
        ReplayResult result;
        try {
            assert envInput instanceof KeYUserProblemFile;

            IntermediatePresentationProofFileParser parser =
                new IntermediatePresentationProofFileParser(proof);
            problemInitializer.tryReadProof(parser, (KeYUserProblemFile) envInput);
            parserResult = parser.getResult();

            // Parser is no longer needed, set it to null to free memory.
            parser = null;

            // For loading, we generally turn on one step simplification to be
            // able to load proofs that used it even if the user has currently
            // turned OSS off.
            StrategyProperties newProps =
                proof.getSettings().getStrategySettings().getActiveStrategyProperties();
            newProps.setProperty(StrategyProperties.OSS_OPTIONS_KEY, StrategyProperties.OSS_ON);
            JavaStrategy.updateStrategySettings(proof, newProps);
            OneStepSimplifier.refreshOSS(proof);

            replayer = new IntermediateProofReplayer(this, proof, parserResult);
            replayResult =
                replayer.replay(problemInitializer.getListener(), problemInitializer.getProgMon());

            lastTouchedNode = replayResult.getLastSelectedGoal() != null
                    ? replayResult.getLastSelectedGoal().node()
                    : proof.root();

        } catch (Exception e) {
            if (parserResult == null || parserResult.errors() == null
                    || parserResult.errors().isEmpty() || replayer == null
                    || replayResult == null || replayResult.getErrors() == null
                    || replayResult.getErrors().isEmpty()) {
                // this exception was something unexpected
                errors.add(e);
            }
        } finally {
            if (parserResult != null) {
                status = parserResult.status();
                errors.addAll(parserResult.errors());
            }
            status += (status.isEmpty() ? "Proof replayed successfully." : "\n\n")
                    + (replayResult != null ? replayResult.getStatus()
                            : "Error while loading proof.");
            if (replayResult != null) {
                errors.addAll(replayResult.getErrors());
            }

            StrategyProperties newProps =
                proof.getSettings().getStrategySettings().getActiveStrategyProperties();
            newProps.setProperty(StrategyProperties.OSS_OPTIONS_KEY, ossStatus);
            JavaStrategy.updateStrategySettings(proof, newProps);
            OneStepSimplifier.refreshOSS(proof);

            result = new ReplayResult(status, errors, lastTouchedNode);
        }


        return result;
    }

    /**
     * Returns the file or folder to load.
     *
     * @return The file or folder to load.
     */
    public Path getFile() {
        return file;
    }

    /**
     * Returns the optional class path entries to use.
     *
     * @return The optional class path entries to use.
     */
    public List<Path> getClassPath() {
        return classPath;
    }

    /**
     * Returns the optional boot class path.
     *
     * @return The optional boot class path.
     */
    public Path getBootClassPath() {
        return bootClassPath;
    }

    /**
     * Returns the instantiated {@link EnvInput} which describes the file to load.
     *
     * @return The instantiated {@link EnvInput} which describes the file to load.
     */
    public @Nullable EnvInput getEnvInput() {
        return envInput;
    }

    /**
     * Returns the instantiated {@link ProblemInitializer} used during the loading process.
     *
     * @return The instantiated {@link ProblemInitializer} used during the loading process.
     */
    public @Nullable ProblemInitializer getProblemInitializer() {
        return problemInitializer;
    }

    /**
     * Returns the instantiated {@link InitConfig} which provides access to the loaded source
     * elements and specifications.
     *
     * @return The instantiated {@link InitConfig} which provides access to the loaded source
     *         elements and specifications.
     */
    public @Nullable InitConfig getInitConfig() {
        return initConfig;
    }

    /**
     * Returns the instantiate proof or {@code null} if no proof was instantiated during loading
     * process.
     *
     * @return The instantiate proof or {@code null} if no proof was instantiated during loading
     *         process.
     */
    public @Nullable Proof getProof() {
        return proof;
    }

    /**
     * Returns the {@link ReplayResult} if available.
     *
     * @return The {@link ReplayResult} or {@code null} if not available.
     */
    public @Nullable ReplayResult getResult() {
        return result;
    }

    public void setProofPath(Path proofFilename) {
        this.proofFilename = proofFilename;
    }

    public void forceNewProfileOfNewProofs(boolean forceNewProfileOfNewProofs) {
        this.forceNewProfileOfNewProofs = forceNewProfileOfNewProofs;
    }

    public boolean isLoadSingleJavaFile() {
        return loadSingleJavaFile;
    }

    public void setLoadSingleJavaFile(boolean loadSingleJavaFile) {
        this.loadSingleJavaFile = loadSingleJavaFile;
    }

    public void setIgnoreWarnings(boolean ignoreWarnings) {
        this.ignoreWarnings = ignoreWarnings;
    }

    public void setAdditionalProfileOptions(@Nullable Configuration additionalProfileOptions) {
        this.additionalProfileOptions = additionalProfileOptions;
    }

    /// An arbitrary object representing additional options for the given profile.
    /// @see ProblemInitializer
    public @Nullable Configuration getAdditionalProfileOptions() {
        return additionalProfileOptions;
    }



    public static class ReplayResult {

        private final Node node;
        private final List<Throwable> errors;
        private final String status;

        public ReplayResult(String status, List<Throwable> errors, Node node) {
            this.status = status;
            this.errors = errors;
            this.node = node;
        }

        public Node getNode() {
            return node;
        }

        public String getStatus() {
            return status;
        }

        public List<Throwable> getErrorList() {
            return errors;
        }

        public boolean hasErrors() {
            return errors != null && !errors.isEmpty();
        }

    }
}
