/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.NonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.Field;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.InterfaceDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.logic.label.OriginTermLabelFactory;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.GenericSort;
import de.uka.ilkd.key.nparser.ChoiceInformation;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.JavaModel;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.io.*;
import de.uka.ilkd.key.proof.io.consistency.FileRepo;
import de.uka.ilkd.key.proof.mgt.AxiomJustification;
import de.uka.ilkd.key.rule.BuiltInRule;
import de.uka.ilkd.key.rule.RewriteTaclet;
import de.uka.ilkd.key.rule.Rule;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.util.Debug;
import de.uka.ilkd.key.util.MiscTools;
import de.uka.ilkd.key.util.ProgressMonitor;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;

import org.key_project.logic.Namespace;
import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.java.StringUtil;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

@NullMarked
public final class ProblemInitializer {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProblemInitializer.class);

    private final Services services;
    private final @Nullable ProgressMonitor progMon;
    private final Set<EnvInput> alreadyParsed = new LinkedHashSet<>();
    private final @Nullable ProblemInitializerListener listener;
    /**
     * the FileRepo responsible for consistency between source code and proofs
     */
    private @Nullable FileRepo fileRepo;
    private ImmutableSet<PositionedString> warnings = DefaultImmutableSet.nil();
    private @Nullable Configuration additionalProfileOptions;

    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------

    /**
     * @param mon the progress monitor; may be {@code null} when no progress reporting is desired
     * @param services the services of the profile to use
     * @param listener the listener for progress and result events; may be {@code null}
     */
    public ProblemInitializer(@Nullable ProgressMonitor mon, Services services,
            @Nullable ProblemInitializerListener listener) {
        this.services = services;
        this.progMon = mon;
        this.listener = listener;
    }

    public ProblemInitializer(Profile profile) {
        this(null, new Services(Objects.requireNonNull(profile, "Given profile is null")), null);
    }

    public ProblemInitializer(Profile profile, @Nullable Configuration additionalProfileOptions) {
        this(profile);
        this.additionalProfileOptions = additionalProfileOptions;
    }

    /// An arbitrary object which is passed to the provided profile, during construction of the
    /// `initConfig`.
    public @Nullable Configuration getAdditionalProfileOptions() {
        return additionalProfileOptions;
    }

    public void setAdditionalProfileOptions(@Nullable Configuration additionalProfileOptions) {
        this.additionalProfileOptions = additionalProfileOptions;
    }

    private void progressStarted(Object sender) {
        if (listener != null) {
            listener.progressStarted(sender);
        }
    }


    // -------------------------------------------------------------------------
    // internal methods
    // -------------------------------------------------------------------------

    private void progressStopped(Object sender) {
        if (listener != null) {
            listener.progressStopped(sender);
        }
    }

    private void proofCreated(ProofAggregate proofAggregate) {
        if (listener != null) {
            listener.proofCreated(this, proofAggregate);
        }
    }

    /**
     * displays the status report in the status line
     */
    private void reportStatus(String status) {
        if (listener != null) {
            listener.resetStatus(this);
            listener.reportStatus(this, status);
        }

    }

    /**
     * displays the status report in the status line and the maximum used by a progress bar
     *
     * @param status the String to be displayed in the status line
     * @param progressMax an int describing what is 100 per cent
     */
    private void reportStatus(String status, int progressMax) {
        if (listener != null) {
            listener.resetStatus(this);
            listener.reportStatus(this, status, progressMax);
        }
    }

    private void reportException(ProofOblInput input, Exception e) {
        if (listener != null) {
            listener.reportException(this, input, e);
        }
    }

    private void setProgress(int progress) {
        if (progMon != null) {
            progMon.setProgress(progress);
        }
    }

    /**
     * Helper for readIncludes().
     */
    private void readLDTIncludes(Includes in, InitConfig initConfig) throws ProofInputException {
        // avoid infinite recursion
        if (in.getLDTIncludes().isEmpty()) {
            return;
        }

        // collect all ldt includes into a single LDTInput
        KeYFile[] keyFile = new KeYFile[in.getLDTIncludes().size()];

        int i = 0;
        reportStatus("Read LDT Includes", in.getIncludes().size());

        for (String name : in.getLDTIncludes()) {
            keyFile[i] = new KeYFile(name,
                Objects.requireNonNull(in.get(name), "Referenced LDT include not found: " + name),
                progMon, initConfig.getProfile(), fileRepo);
            i++;
            setProgress(i);
        }

        LDTInput ldtInp = new LDTInput(keyFile, (status, progress) -> {
            ProblemInitializer.this.reportStatus(status);
            ProblemInitializer.this.setProgress(progress);
        }, Objects.requireNonNull(initConfig.getProfile(),
            "The init config always provides a profile"));

        // read the LDTInput
        readEnvInput(ldtInp, initConfig);
    }

    /**
     * Helper for readEnvInput().
     */
    private void readIncludes(EnvInput envInput, InitConfig initConfig) throws ProofInputException {
        envInput.setInitConfig(initConfig);

        Includes in = envInput.readIncludes();

        // read LDT includes
        readLDTIncludes(in, initConfig);

        // read normal includes
        reportStatus("Read Includes", in.getIncludes().size());
        int i = 0;
        for (String fileName : in.getIncludes()) {
            KeYFile keyFile =
                new KeYFile(fileName,
                    Objects.requireNonNull(in.get(fileName),
                        "Referenced include not found: " + fileName),
                    progMon, envInput.getProfile(), fileRepo);
            readEnvInput(keyFile, initConfig);
            setProgress(++i);
        }
    }

    /**
     * Returns the {@code .java} and {@code .jml} files in a Java source folder and its
     * subfolders. A {@code .jml} file specifies the class of the {@code .java} file with the same
     * name (JML RM §17.1). Helper for readJava().
     * <p>
     * The files walked in a Java directory are regular files whose file name is never
     * {@code null}; the dereference of the (nullable) file-name path is suppressed with a scoped
     * key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private Collection<Path> getClasses(Path javaRoot) throws ProofInputException {
        if (Files.isDirectory(javaRoot)) {
            try (var walker = Files.walk(javaRoot)) {
                return walker.filter(it -> !it.toFile().isDirectory()
                        && (it.getFileName().toString().endsWith(".java")
                                || it.getFileName().toString().endsWith(".jml")))
                        .toList();
            } catch (IOException e) {
                throw new ProofInputException(
                    "Reading java model path " + javaRoot + " resulted into an error.", e);
            }
        } else {
            throw new ProofInputException(
                "Java model path " + javaRoot + " not found or is not a directory.");
        }
    }


    /**
     * Helper for readEnvInput().
     * <p>
     * The included files are regular files whose file name is never {@code null}; the dereference
     * of the (nullable) file-name path is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private void readJava(EnvInput envInput, InitConfig initConfig) throws ProofInputException {
        // read Java source and classpath settings
        envInput.setInitConfig(initConfig);
        final JavaService javaService = initConfig.getServices().getJavaService();

        final Path javaPath = envInput.readJavaPath();
        final List<Path> classPath = envInput.readClassPath();
        final Path bootClassPath = javaService.getBootClassPath();

        if (fileRepo != null) {
            // set the paths in the FileRepo (all three methods can deal with null parameters)
            fileRepo.setJavaPath(javaPath);
            // cp and bcp should have been set earlier (in activateJava)
            // fileRepo.setClassPath(classPath);
            // fileRepo.setBootClassPath(bootClassPath);
        }

        // weigl: 2021-01, Early including the includes of the KeYUserProblemFile,
        // this allows to use included symbols inside JML.
        final Includes includes = envInput.readIncludes();
        for (var fileName : includes.getRuleSets()) {
            KeYFile keyFile =
                new KeYFile(fileName.file().getFileName().toString(), fileName, progMon,
                    envInput.getProfile(), fileRepo);
            readEnvInput(keyFile, initConfig);
        }

        reportStatus("Reading Java libraries");
        LOGGER.debug("Reading Java libraries");
        javaService.parseSpecialClasses(fileRepo);
        if (javaPath != null) {
            reportStatus("Reading Java source");
            LOGGER.debug("Reading Java source");
            Collection<Path> classes = getClasses(javaPath);
            if (envInput.isIgnoreOtherJavaFiles()) {
                Path file = envInput.getJavaFile();
                if (file != null && classes.contains(file)) {
                    String name = file.getFileName().toString();
                    Path specification = file.resolveSibling(
                        name.substring(0, name.length() - ".java".length()) + ".jml");
                    classes = classes.contains(specification) ? List.of(file, specification)
                            : List.of(file);
                }
            }
            try {
                javaService.readCompilationUnits(javaPath, classes, fileRepo);
            } catch (IOException e) {
                throw new ProofInputException("Failed to read file", e);
            } catch (BuildingExceptions e) {
                // Include the concrete parse problems in the message (not just the path), so the
                // reason is visible even where only the message is shown (logs, plain getMessage).
                throw new ProofInputException(
                    "Failed to parse Java source in " + javaPath + ":\n" + e.getMessage(), e);
            }
        }
        Path initialFile = envInput.getInitialFile();
        initConfig.getServices().setJavaModel(
            JavaModel.createJavaModel(javaPath, classPath, bootClassPath, includes,
                initialFile));

        // Pre-materialise the default execution context (the synthetic __Default__ class) here,
        // single-threaded, so the matcher never has to register it lazily during proving. Otherwise
        // the first match of a context-block modality without an explicit execution context would
        // parse and register __Default__ on the proving path (see
        // ContextStatementBlock#matchInnerExecutionContext and
        // JavaInfo#getDefaultExecutionContext),
        // which races under the parallel prover. Materialising it now keeps the Java type model
        // fixed once proving starts. Unconditional on purpose: inline-program proofs can need it
        // even when javaPath is null, and it is a no-op when already created.
        initConfig.getServices().getJavaInfo().getDefaultExecutionContext();
    }

    /**
     * Removes all schema variables, all generic sorts and all sort-depending symbols for a generic
     * sort out of the namespaces. Helper for readEnvInput().
     * <p>
     * See bug report #1185, #1189 (in Mantis)
     */
    private void cleanupNamespaces(InitConfig initConfig) {
        Namespace<QuantifiableVariable> newVarNS = new Namespace<>();
        Namespace<Sort> newSortNS = new Namespace<>();
        Namespace<Function> newFuncNS = new Namespace<>();
        for (Sort n : initConfig.sortNS().allElements()) {
            if (!(n instanceof GenericSort)) {
                newSortNS.addSafely(n);
            }
        }
        for (Function n : initConfig.funcNS().allElements()) {
            if (!(n instanceof ParametricFunctionInstance pfi
                    && pfi.getArgs().stream().anyMatch(a -> a.sort() instanceof GenericSort))) {
                newFuncNS.addSafely(n);
            }
        }
        initConfig.getServices().getNamespaces().setVariables(newVarNS);
        initConfig.getServices().getNamespaces().setSorts(newSortNS);
        initConfig.getServices().getNamespaces().setFunctions(newFuncNS);
    }

    public void readEnvInput(EnvInput envInput, InitConfig initConfig) throws ProofInputException {
        if (alreadyParsed.add(envInput)) {
            // read includes
            if (!(envInput instanceof LDTInput)) {
                readIncludes(envInput, initConfig);
            }

            // read envInput itself
            reportStatus("Reading " + envInput.name());
            LOGGER.info("Reading KeY file '{}'", envInput.name());
            envInput.setInitConfig(initConfig);
            warnings = warnings.union(envInput.read());

            // reset the variables namespace
            initConfig.namespaces().setVariables(new Namespace<>());
        }
    }

    private void populateNamespaces(Term term, NamespaceSet namespaces,
            Goal rootGoal) {
        for (int i = 0; i < term.arity(); i++) {
            populateNamespaces(term.sub(i), namespaces, rootGoal);
        }

        if (term.op() instanceof Function fn) {
            namespaces.functions().add(fn);
        } else if (term.op() instanceof ProgramVariable pv) {
            if (namespaces.programVariables().lookup(pv.name()) == null) {
                rootGoal.addProgramVariable((ProgramVariable) term.op());
            }
        } else if (term.op() instanceof ElementaryUpdate eu) {
            final ProgramVariable pv = (ProgramVariable) eu.lhs();
            if (namespaces.programVariables().lookup(pv.name()) == null) {
                rootGoal.addProgramVariable(pv);
            }
        } else if (term.op() instanceof JModality mod) {
            final ProgramElement pe = mod.programBlock().program();
            final Services serv = rootGoal.proof().getServices();
            final ImmutableSet<LocationVariable> freeProgVars =
                MiscTools.getLocalIns(pe, serv).union(MiscTools.getLocalOuts(pe, serv));
            for (ProgramVariable pv : freeProgVars) {
                if (namespaces.programVariables().lookup(pv.name()) == null) {
                    rootGoal.addProgramVariable(pv);
                }
            }
        }
    }

    /**
     * Ensures that the passed proof's namespaces contain all functions and program variables used
     * in its root sequent.
     * <p>
     * Every opened proof has a root node; the dereference of the (nullable) root node is
     * suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private void populateNamespaces(Proof proof) {
        final NamespaceSet namespaces = proof.getNamespaces();
        final Goal rootGoal = proof.openGoals().head();
        for (SequentFormula cf : proof.root().sequent()) {
            populateNamespaces(cf.formula(), namespaces, rootGoal);
        }
    }

    /**
     * Updates the global settings the taclet options that declared in
     * {@code optionDeclaration.key}.
     * A proof created afterwards inherits these settings unless it overwrites it.
     */
    private InitConfig determineEnvironment(ProofOblInput po, InitConfig initConfig) {
        ProofSettings.DEFAULT_SETTINGS.getChoiceSettings().updateChoices(initConfig.choiceNS(),
            initConfig.getCategory2DefaultChoices(), false);
        return initConfig;
    }

    /**
     * Registers the rules of all proofs contained in the loaded proof aggregate.
     *
     * @param problem The proof obligation that was loaded.
     * @param pl The proof aggregate whose proofs are set up, or {@code null} if loading failed.
     * @throws ProofInputException If no proof could be set up.
     *         <p>
     *         Each loaded proof has an init config and a profile; the dereferences of the
     *         (nullable)
     *         init configs and the profile are suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private void setUpProofHelper(ProofOblInput problem, @Nullable ProofAggregate pl)
            throws ProofInputException {
        if (pl == null) {
            throw new ProofInputException("No proof");
        }

        // register non-built-in rules
        Proof[] proofs = pl.getProofs();
        reportStatus("Registering rules", proofs.length * 10);
        for (int i = 0; i < proofs.length; i++) {
            proofs[i].getInitConfig().registerRules(proofs[i].getInitConfig().getTaclets(),
                AxiomJustification.INSTANCE);
            setProgress(3 + i * proofs.length);
            // register built in rules
            Profile profile = proofs[i].getInitConfig().getProfile();
            final ImmutableList<BuiltInRule> rules =
                profile.getStandardRules().standardBuiltInRules();
            int j = 0;
            final int step = !rules.isEmpty() ? (7 / rules.size()) : 0;
            for (Rule r : rules) {
                proofs[i].getInitConfig().registerRule(r, profile.getJustification(r));
                setProgress((++j) * step + 3 + i * proofs.length);
            }
            if (step == 0) {
                setProgress(10 + i * proofs.length);
            }

            // TODO: refactor Proof.setNamespaces() so this becomes unnecessary
            proofs[i].setNamespaces(proofs[i].getNamespaces());
            populateNamespaces(proofs[i]);
        }
    }

    private void activateInitConfigJava(InitConfig config, EnvInput envInput,
            @Nullable FileRepo fileRepo) {
        var bootClassPath = envInput.readBootClassPath();
        var classPath = envInput.readClassPath();
        config.getServices().activateJava(bootClassPath,
            classPath != null ? classPath : Collections.emptyList(), fileRepo);

        if (fileRepo != null) {
            fileRepo.setClassPath(classPath);
            fileRepo.setBootClassPath(bootClassPath);
            config.setFileRepo(fileRepo);
        }
    }

    /**
     * Creates an input config for the given env input
     *
     * @param envInput the env input
     * @return a *new* config
     * @throws ProofInputException on load error
     */
    private InitConfig createInitConfigFor(EnvInput envInput) throws ProofInputException {
        Profile profile = services.getProfile();
        String inputDigest = BaseConfigCache.computeClasspathDigest(envInput);
        if (BaseConfigCache.matchesCachedConfig(profile, inputDigest)) {
            return BaseConfigCache.getBaseInputConfig().copy();
        }

        InitConfig config = new InitConfig(services);
        activateInitConfigJava(config, envInput, fileRepo);

        // the first time, read in standard rules
        ImmutableList<RuleSource> tacletBases = profile.getStandardRules().getTacletBase();
        if (tacletBases != null) {
            for (RuleSource tacletBase : tacletBases) {
                KeYFile tacletBaseFile = new KeYFile(
                    "taclet base (%s)".formatted(tacletBase.file().getFileName()),
                    tacletBase, progMon, profile, null);
                readEnvInput(tacletBaseFile, config);
            }
        }

        // remove traces of the generic sorts within the base configuration
        cleanupNamespaces(config);

        // cache the last used init config
        BaseConfigCache.setBaseInputConfig(config, inputDigest);
        config = config.copy();
        return config;
    }

    /**
     * Creates an initConfig / a proof environment and reads an EnvInput into it
     * <p>
     * The profile of the created init config is always set; the dereference of the (nullable)
     * profile is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    public InitConfig prepare(EnvInput envInput) throws ProofInputException {
        progressStarted(this);
        alreadyParsed.clear();
        InitConfig initConfig = createInitConfigFor(envInput);
        // TODO maybe just reset java services here
        InitConfig ic = prepare(envInput, initConfig);
        if (Debug.ENABLE_DEBUG) {
            printMatcher(ic);
            print(ic);
        }

        if (envInput instanceof KeYUserProblemFile uf) {
            ic.setHeader(uf.getProblemHeader());
        }

        // applied after envInput/KeYUserProblemFile was read, and its setting are active.
        var warnings = ic.getProfile()
                .prepareInitConfig(ic, additionalProfileOptions);
        addWarnings(warnings);
        ic.computeDefaults(new ChoiceInformation());
        return ic;
    }

    private void addWarnings(List<String> warnings) {
        this.warnings =
            this.warnings.add(warnings.stream().map(PositionedString::new).toList());
    }

    private void print(Proof firstProof) {
        File taclets1;
        try {
            taclets1 = File.createTempFile("proof", ".txt");
        } catch (IOException e) {
            LOGGER.warn("Failed to create temp file", e);
            return;
        }
        LOGGER.debug("Taclets under: {}", taclets1);
        try (PrintWriter out =
            new PrintWriter(new BufferedWriter(new FileWriter(taclets1, StandardCharsets.UTF_8)))) {
            out.print(firstProof.toString());
        } catch (IOException e) {
            LOGGER.warn("Failed write proof", e);
        }
    }

    private void printMatcher(InitConfig ic) {
        try {
            File findJavaAst = File.createTempFile("findJavaAst", ".txt");
            LOGGER.debug("Java AST matchers under: {}", findJavaAst);
            try (PrintWriter out = new PrintWriter(findJavaAst, StandardCharsets.UTF_8)) {
                final List<Taclet> taclets = new ArrayList<>(ic.activatedTaclets());
                taclets.sort(Comparator.comparing(a -> a.name().toString()));

                for (Taclet taclet : taclets) {
                    try {
                        var rw = (RewriteTaclet) taclet;
                        var s = rw.find();
                        var jb = s.javaBlock();
                        if (!jb.toString().equals("{}")) {
                            out.format(
                                "\n===  %s ======================================================\n",
                                taclet.name());
                            toSexpr((NonTerminalProgramElement) jb.program(), 0, out);
                            out.println();
                        }
                    } catch (ClassCastException ignore) {
                    }
                }
                out.flush();
            } catch (IOException e) {
                LOGGER.warn("Failed to save", e);
            }
        } catch (IOException e) {
            LOGGER.warn("Failed to create temp file", e);
        }
    }

    private void toSexpr(NonTerminalProgramElement s, int level, PrintWriter out) {
        out.write(StringUtil.repeat(" ", level));
        out.write(s.getClass().getSimpleName());
        out.write("\t");
        out.write(s.toString().replace('\n', ' '));
        out.write("\n");
        for (int i = 0; i < s.getChildCount(); i++) {
            toSexpr((NonTerminalProgramElement) s.getChildAt(i), level + 2, out);
            out.write("\n");
        }
    }

    private void print(InitConfig ic) {
        File taclets1;
        try {
            taclets1 = File.createTempFile("taclets", ".txt");
        } catch (IOException e) {
            LOGGER.warn("Failed to create temp file", e);
            return;
        }
        LOGGER.debug("Taclets under: {}", taclets1);
        try (PrintWriter out =
            new PrintWriter(new BufferedWriter(new FileWriter(taclets1, StandardCharsets.UTF_8)))) {
            out.format("Date: %s%n", new Date());

            out.format("Choices: %n");
            ic.getActivatedChoices().forEach(i -> out.format("\t%s%n", i));

            out.format("Activated Taclets: %n");
            final List<Taclet> taclets = new ArrayList<>(ic.activatedTaclets());
            taclets.sort(Comparator.comparing(a -> a.name().toString()));
            for (Taclet taclet : taclets) {
                out.format("== %s (%s) =========================================%n", taclet.name(),
                    taclet.displayName());
                out.println(taclet);
                out.format("-----------------------------------------------------%n");
            }
        } catch (IOException e) {
            LOGGER.warn("Failed to save", e);
        }
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    private void configureTermLabelSupport(InitConfig initConfig) {
        initConfig.getServices().setOriginFactory(
            ProofIndependentSettings.DEFAULT_INSTANCE.getTermLabelSettings()
                    .getUseOriginLabels()
                            ? new OriginTermLabelFactory()
                            : null);
    }

    /**
     * Prepares the init config for the given reference config by reading the environment input
     * and registering the symbols of the Java model.
     *
     * @param envInput The environment input to read.
     * @param referenceConfig The init config to prepare.
     * @return The prepared init config.
     * @throws ProofInputException If the environment input cannot be read.
     *         <p>
     *         The heap LDT of a prepared init config is always present (the assertion at its
     *         retrieval is
     *         an internal check); the dereference is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private InitConfig prepare(EnvInput envInput, InitConfig referenceConfig)
            throws ProofInputException {
        // create initConfig
        InitConfig initConfig = referenceConfig.copy();

        configureTermLabelSupport(initConfig);

        // read Java
        readJava(envInput, initConfig);

        // register function and predicate symbols defined by Java program
        var services = initConfig.getServices();
        final JavaInfo javaInfo = services.getJavaInfo();
        assert javaInfo != null;
        final Namespace<Function> functions =
            services.getNamespaces().functions();
        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();
        assert heapLDT != null;
        for (KeYJavaType kjt : javaInfo.getAllKeYJavaTypes()) {
            final Type type = kjt.getJavaType();
            if (type instanceof ClassDeclaration || type instanceof InterfaceDeclaration) {
                for (Field f : javaInfo.getAllFields((TypeDeclaration) type)) {
                    final ProgramVariable pv = (ProgramVariable) f.getProgramVariable();
                    if (pv instanceof LocationVariable lv) {
                        heapLDT.getFieldSymbolForPV(lv, initConfig.getServices());
                    }
                }
            }
            for (ProgramMethod pm : javaInfo.getAllProgramMethodsLocallyDeclared(kjt)) {
                if (pm == null) {
                    continue; // weigl 2021-11-10
                }
                if (!(pm.isVoid() || pm.isConstructor())) {
                    functions.add(pm);
                }
            }
        }

        // read envInput
        readEnvInput(envInput, initConfig);

        // remove generic sorts defined in KeY file
        cleanupNamespaces(initConfig);

        // done
        progressStopped(this);
        return initConfig;
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    /**
     * Loads the proof obligation into the init config and reports the resulting proof aggregate.
     *
     * @param initConfig The init config to load the obligation into.
     * @param po The proof obligation to load.
     * @return The loaded proof aggregate.
     * @throws ProofInputException If the obligation cannot be loaded.
     *         <p>
     *         The proof obligation always yields a proof aggregate after being read; the
     *         dereference of
     *         the (nullable) aggregate is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    public ProofAggregate startProver(InitConfig initConfig, ProofOblInput po)
            throws ProofInputException {
        progressStarted(this);
        try {
            // determine environment
            initConfig = determineEnvironment(po, Objects.requireNonNull(initConfig));


            // read problem
            reportStatus("Loading problem \"" + po.name() + "\"");
            po.readProblem();
            ProofAggregate pa = po.getPO();
            // final work
            setUpProofHelper(po, pa);

            if (Debug.ENABLE_DEBUG) {
                print(Objects.requireNonNull(pa.getFirstProof(),
                    "A loaded proof aggregate always contains a first proof"));
            }

            // done
            proofCreated(Objects.requireNonNull(pa,
                "The proof aggregate is non-null: setUpProofHelper already rejected null"));
            return pa;
        } catch (Exception e) {
            // This has been generalised from ProofInputException to not miss exceptions
            reportException(po, e);
            throw e;
        } finally {
            progressStopped(this);
        }
    }


    public ProofAggregate startProver(EnvInput envInput, ProofOblInput po)
            throws ProofInputException {
        return startProver(prepare(envInput), po);
    }

    public void tryReadProof(IProofFileParser pfp, KeYUserProblemFile kupf)
            throws ProofInputException {
        reportStatus("Loading proof", kupf.getNumberOfChars());
        try {
            kupf.readProof(pfp);
            setProgress(kupf.getNumberOfChars() / 2);
        } catch (IOException e) {
            throw new ProofInputException(e);
        } finally {
            kupf.close();
            setProgress(kupf.getNumberOfChars());
        }
    }

    /**
     * Returns the found warnings.
     *
     * @return The found warnings.
     */
    public ImmutableSet<PositionedString> getWarnings() {
        return warnings;
    }

    /**
     * Sets the FileRepo responsible for consistency between source code and proof.
     *
     * @param fileRepo the FileRepo to set
     */
    public void setFileRepo(FileRepo fileRepo) {
        this.fileRepo = fileRepo;
    }

    public @Nullable ProblemInitializerListener getListener() {
        return listener;
    }

    public @Nullable ProgressMonitor getProgMon() {
        return progMon;
    }

    public interface ProblemInitializerListener {
        void proofCreated(ProblemInitializer sender, ProofAggregate proofAggregate);

        void progressStarted(Object sender);

        void progressStopped(Object sender);

        void reportStatus(Object sender, String status, int progress);

        void reportStatus(Object sender, String status);

        void resetStatus(Object sender);

        void reportException(Object sender, ProofOblInput input, Exception e);

        default void showIssueDialog(Collection<PositionedString> issues) {
        }
    }
}
