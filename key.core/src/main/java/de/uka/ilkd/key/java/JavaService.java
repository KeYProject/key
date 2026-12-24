/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.ast.JPContext;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.FieldSpecification;
import de.uka.ilkd.key.java.ast.declaration.JavaDeclaration;
import de.uka.ilkd.key.java.ast.declaration.Modifier;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.loader.*;
import de.uka.ilkd.key.java.loader.JmlFileOrigin;
import de.uka.ilkd.key.java.loader.JmlModifierCheck;
import de.uka.ilkd.key.java.transformations.KeYJavaPipeline;
import de.uka.ilkd.key.java.transformations.pipeline.ConstantStringExpressionEvaluator;
import de.uka.ilkd.key.java.transformations.pipeline.TransformationPipelineServices;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.JavaLogger;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.io.consistency.FileRepo;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.util.DirectoryFileCollection;
import de.uka.ilkd.key.util.FileCollection;
import de.uka.ilkd.key.util.ZipFileCollection;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.logic.Namespace;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.Pair;

import com.github.javaparser.*;
import com.github.javaparser.Position;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.key.sv.KeyContextStatementBlock;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.VoidType;
import com.github.javaparser.ast.visitor.VoidVisitor;
import com.github.javaparser.ast.visitor.VoidVisitorAdapter;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.model.typesystem.NullType;
import com.github.javaparser.resolution.types.ResolvedPrimitiveType;
import com.github.javaparser.resolution.types.ResolvedVoidType;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Facade for the JavaParser.
 * <p>
 * This class allows you to configure a classpath, and source path.
 * To parse Java source files, to process them in the Java2Java pipeline
 * and to have a proper symbol resolution.
 *
 * @author Alexander Weigl
 * @version 1 (19.02.22)
 */
public class JavaService {
    private static final Logger LOGGER = LoggerFactory.getLogger(JavaService.class);

    /**
     * this mapping stores the relation between recoder and KeY entities in a
     * bidirectional way.
     * <p>
     * It is used for syntactical structures and types.
     */
    private final KeYJPMapping mapping;

    /**
     * Counter used to enumerate the anonymous implicit classes used in parsing of Java Fragments
     */
    private static final AtomicInteger INTERACT_COUNTER = new AtomicInteger();

    /**
     * the object that handles the transformation from recoder AST to KeY AST
     */
    private final JP2KeYConverter converter;

    /**
     * the object that handles the transformation from recoder types to KeY
     * types
     */
    private final JP2KeYTypeConverter typeConverter;

    private final Services services;
    private final JavaParserFactory programFactory;

    /**
     * the File object that describes the directory from which the internal
     * classes are to be read. They are read in differently - therefore the
     * second category. A null value indicates that the boot classes are to
     * be read from an internal repository.
     */
    @NonNull
    private final Path bootClassPath;

    private final FileRepo fileRepo;

    /**
     * A list of {@link File} objects that describes the classpath to be searched
     * for classes or Java files.
     */
    @NonNull
    private final Collection<Path> libraryPath;

    public JavaService(Services services, @NonNull Path bootClassPath,
            @NonNull Collection<Path> libraryPath, FileRepo fileRepo) {
        this.services = services;
        this.mapping = new KeYJPMapping();
        this.bootClassPath = bootClassPath;
        this.libraryPath = libraryPath;
        this.fileRepo = fileRepo;
        programFactory = new JavaParserFactory(services);
        typeConverter = new JP2KeYTypeConverter(services, programFactory.getTypeSolver(), mapping);
        converter = new JP2KeYConverter(services, new Namespace<>());
    }

    private JavaService(JavaService o, Services services) {
        this.services = services;
        this.bootClassPath = o.bootClassPath;
        this.libraryPath = o.libraryPath;
        // TODO: copy filerepo instead?
        this.fileRepo = o.fileRepo;
        this.mapping = o.mapping.copy();
        programFactory = o.programFactory.copy(services);
        typeConverter = new JP2KeYTypeConverter(services, programFactory.getTypeSolver(), mapping);
        converter = new JP2KeYConverter(services, new Namespace<>());
    }

    public JavaService copy(Services services) {
        return new JavaService(this, services);
    }

    /**
     * Returns the contract domain of this service.
     *
     * @return the contract domain
     */
    public JavaDeclaration.ContractDomain getContractDomain() {
        return mapping.getContractDomain();
    }

    /**
     * return the associated converter object
     *
     * @return not null
     */
    public JP2KeYConverter getConverter(Namespace<SchemaVariable> schemaVariables) {
        return new JP2KeYConverter(services, schemaVariables);
    }

    /**
     * return the associated type converter object
     *
     * @return not null
     */
    @NonNull
    public JP2KeYTypeConverter getTypeConverter() {
        return typeConverter;
    }

    @NonNull
    public KeYJPMapping getMapping() {
        return mapping;
    }

    @NonNull
    public Path getBootClassPath() {
        return bootClassPath;
    }

    @NonNull
    public Collection<Path> getLibraryPath() {
        return Collections.unmodifiableCollection(libraryPath);
    }

    private static BuildingIssue buildingIssueFromProblem(String source, Problem problem) {
        var loc = problem.getLocation()
                .flatMap(TokenRange::toRange)
                .map(b -> b.begin)
                .orElse(new Position(-1, -1));
        return new BuildingIssue(simplifyJavaParserMessage(problem.getVerboseMessage()),
            problem.getCause().orElse(null), false,
            JavaSourceLocations.positionFromJP(loc), source);
    }

    /**
     * JavaParser reports pure syntax errors as
     * {@code "Parse error. Found \"X\", expected one of <very long token list>"}. The generic
     * "Parse error" lead-in and the exhaustive token list are hard to read. This method rewrites
     * such messages into a clearer "Java syntax error: unexpected X" form and shortens an
     * over-long list of expected alternatives. Messages that do not follow this pattern (e.g.
     * semantic problems) are returned unchanged.
     *
     * @param message the original (verbose) JavaParser problem message
     * @return a more readable message
     */
    static String simplifyJavaParserMessage(@Nullable String message) {
        if (message == null) {
            return "";
        }
        String result = message.replace("Parse error. Found", "Java syntax error: unexpected");
        int idx = result.indexOf("expected one of");
        if (idx >= 0) {
            String head = result.substring(0, idx);
            String[] items =
                result.substring(idx + "expected one of".length()).trim().split("\\s+");
            // Drop JavaCard / schema-internal alternatives (e.g. "#abortJavaCardTransaction");
            // they are noise for ordinary Java source and otherwise crowd out the relevant ones.
            List<String> relevant = Arrays.stream(items)
                    .filter(t -> !t.startsWith("\"#"))
                    .collect(Collectors.toList());
            if (relevant.isEmpty()) {
                relevant = Arrays.asList(items);
            }
            final int limit = 6;
            String list = relevant.size() > limit
                    ? String.join(" ", relevant.subList(0, limit)) + " ..."
                    : String.join(" ", relevant);
            result = head + "expected one of " + list;
        }
        return humanizeJavaParserJargon(cleanFoundToken(result));
    }

    /**
     * Rewrites JavaParser symbol-solver jargon into the user-facing wording KeY uses elsewhere:
     * {@code "Unsolved symbol : Foobar"} becomes {@code "Cannot resolve 'Foobar'. No variable,
     * field, or type with this name is in scope here (check for typos)."}. Text without that jargon
     * is returned unchanged.
     *
     * @param message a message that may contain JavaParser symbol-solver jargon
     * @return the message with that jargon humanized
     */
    public static String humanizeJavaParserJargon(@Nullable String message) {
        if (message == null) {
            return "";
        }
        return message.replaceAll("Unsolved symbol\\s*:\\s*([A-Za-z_$][\\w$.]*)",
            "Cannot resolve '$1'. No variable, field, or type with this name is in scope here "
                + "(check for typos)");
    }

    /**
     * The offending token quoted in a JavaParser message can be a multi-line construct (e.g. a
     * block comment); its raw text - with (escaped) line breaks - makes the message span many
     * lines. Collapse the internal whitespace of that quoted {@code unexpected "..."} token to
     * single spaces and shorten it if very long, so the message stays on one readable line.
     *
     * @param message a JavaParser message whose lead-in has already been rewritten
     * @return the message with its offending token collapsed to a single line
     */
    private static String cleanFoundToken(String message) {
        // JavaParser writes the offending token as {@code unexpected "..."} (note: it can use more
        // than one space); match one-or-more spaces so the token is found and collapsed.
        Matcher m = Pattern.compile("unexpected\\s+\"(.*?)\"", Pattern.DOTALL).matcher(message);
        if (!m.find()) {
            return message;
        }
        String token = m.group(1).replaceAll("\\\\[nrt]|\\s+", " ").trim();
        final int max = 60;
        if (token.length() > max) {
            token = token.substring(0, max) + "…";
        }
        return message.substring(0, m.start(1)) + token + message.substring(m.end(1));
    }

    // region parsing of compilation units
    private <T> T unwrapParseResult(String source, ParseResult<T> result) {
        return unwrapParseResult(problem -> source, result);
    }

    private <T> T unwrapParseResult(Function<Problem, String> sourceOf, ParseResult<T> result) {
        if (result.isSuccessful()) {
            assert result.getResult().isPresent();
            return result.getResult().get();
        }
        if (result.getProblems().isEmpty()) {
            throw new UnsupportedOperationException("Parser returned null value and no errors");
        }

        List<Problem> problems = result.getProblems();
        if (problems.stream().anyMatch(JavaService::isJmltkMethodLevelGap)) {
            // JMLtk reports hard problems for method level JML comments its grammar cannot
            // parse (KeY extension statements like merge points, proof scripts, obtain
            // clauses, ...). The JMLTransformer handles these KeY-specific leftovers locally,
            // so they do not constitute errors here.
            problems = problems.stream()
                    .filter(p -> !isJmltkMethodLevelGap(p) && !isJmltkInternalParseProblem(p))
                    .toList();
            if (problems.isEmpty() && result.getResult().isPresent()) {
                if (result.getResult().get() instanceof CompilationUnit cu
                        && !cu.containsData(Node.SYMBOL_RESOLVER_KEY)) {
                    // The JavaParser's symbol resolver post-processor only runs on successful
                    // parses; the tolerated leftover problems above suppressed it. Re-inject the
                    // resolver so that later resolution requests (e.g. ImplicitFieldAdder) work.
                    getSymbolResolver().inject(cu);
                }
                return result.getResult().get();
            }
        }

        var errors = new ArrayList<BuildingIssue>(problems.size());
        for (Problem problem : problems) {
            errors.add(buildingIssueFromProblem(sourceOf.apply(problem), problem));
        }

        throw new BuildingExceptions(errors);
    }

    /**
     * The problem JMLtk reports for a method level JML comment that its own grammar could not
     * parse at all (message prefix "Could not handle the JML comment.", see
     * {@code JmlProcessor.handleJmlStatementLevel}). The comment group stays in the AST as a
     * {@code JmlDocStmt} leftover that the {@code JMLTransformer} handles locally.
     */
    private static boolean isJmltkMethodLevelGap(Problem problem) {
        return problem.getMessage().startsWith("Could not handle the JML comment.");
    }

    /**
     * The ANTLR syntax error problems that accompany a {@link #isJmltkMethodLevelGap} gap: they
     * stem from JMLtk's internal re-parse of the sanitized comment text (hence without a
     * location in the source file) and are only tolerated when such a gap was reported. Problems
     * with a proper source location are kept, as are internal re-parse problems of class level
     * JML (which do not go through the method level gap reporting).
     */
    private static boolean isJmltkInternalParseProblem(Problem problem) {
        return problem.getLocation().isEmpty()
                && problem.getMessage().startsWith("Encountered unexpected token");
    }

    /**
     * Checks the JML modifiers of the merged compilation units and translates their JML comments.
     */
    private void processJml(List<CompilationUnit> units) {
        for (CompilationUnit unit : units) {
            CompilationUnitMerger.processPendingJml(unit, this::processJml);
            checkJmlModifiers(unit);
            processJml(unit);
        }
    }

    private void checkJmlModifiers(CompilationUnit unit) {
        if (ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML()) {
            JmlModifierCheck.check(unit);
        }
    }

    private void processJml(CompilationUnit unit) {
        var file = unit.getStorage().map(storage -> storage.getPath()).orElse(null);
        var origin = JmlFileOrigin.of(unit);
        // a problem in JML that was merged from a .jml file is located in that file
        Function<Problem, String> sourceOf = problem -> problem.getLocation()
                .flatMap(tokens -> tokens.toRange())
                .flatMap(origin::fileAt)
                .map(uri -> Path.of(uri).toString())
                .orElse(String.valueOf(file));
        unwrapParseResult(sourceOf, programFactory.processJml(unit));
        origin.apply();
    }

    private ParseResult<CompilationUnit> parseCompilationUnit(Path filename,
            @Nullable FileRepo fileRepo) throws IOException {
        Reader is;
        if (fileRepo != null) {
            is = new InputStreamReader(fileRepo.getInputStream(filename));
        } else {
            is = Files.newBufferedReader(filename);
        }
        try (BufferedReader br = new BufferedReader(is)) {
            ParseResult<CompilationUnit> cu = programFactory.parseCompilationUnitWithoutJml(br);
            if (cu.getResult().isPresent()) {
                cu.getResult().get().setStorage(filename);
            }
            return cu;
        }
    }

    /**
     * read compilation units, given as a collection of {@link Path}s.
     *
     * @param parent directory ro relativize files
     * @param files the files to read
     * @param repo the repo to use for reading
     * @return a list of KeY structured compilation units.
     */
    @SuppressWarnings("deprecation") // JavaLogger.print is deprecated; used for AST diagnostics
    public List<de.uka.ilkd.key.java.ast.CompilationUnit> readCompilationUnits(
            Path parent,
            Collection<Path> files, FileRepo repo)
            throws IOException, BuildingExceptions {
        parseSpecialClasses(repo);
        var orderedFiles = files.stream()
                .sorted(Comparator.comparing(it -> it.toAbsolutePath().normalize().toString()))
                .toList();
        var cus = new ArrayList<CompilationUnit>(orderedFiles.size());
        for (Path file : orderedFiles) {
            var cu = unwrapParseResult(file.toString(), parseCompilationUnit(file, repo));
            if (cu.getPackageDeclaration().isEmpty()) {
                fixupPackageDeclaration(cu, parent.relativize(file).toString());
            }
            cus.add(cu);
        }
        // the merger resolves type names in the units, so the type solver has to know them
        programFactory.addUserClasses(cus);
        List<CompilationUnit> otherSources = new ArrayList<>(programFactory.getBootClasses());
        otherSources.addAll(programFactory.getLibraryClasses());
        var merged = CompilationUnitMerger.merge(cus, otherSources);
        CompilationUnitMerger.checkJavaFiles(merged);
        processJml(merged);
        // the merge drops the .jml units, so the type solver has to know the merged units instead
        programFactory.removeUserClasses(cus);
        programFactory.addUserClasses(merged);
        transformModel(Collections.unmodifiableList(merged));
        var result = new ArrayList<de.uka.ilkd.key.java.ast.CompilationUnit>(merged.size());
        for (CompilationUnit cu : merged) {
            final var e = converter.processCompilationUnit(cu);
            result.add(e);
            JavaLogger.print(cu.getStorage().get().getPath().toUri(), e);
        }
        return result;
    }

    /**
     * read a compilation unit, given as a string.
     *
     * @param text a string represents a compilation unit
     * @return a KeY structured compilation unit.
     */
    public de.uka.ilkd.key.java.ast.CompilationUnit readCompilationUnit(String text) {
        if (services.getJavaInfo().isTypeRegistrationSealed()) {
            // The type model is sealed for the duration of a (parallel) proof run; registering a
            // new type here would be a lazy registration on the proving path, racing the shared
            // model. Fail fast rather than corrupt it. All types must be registered before proving
            // starts -- see the ProblemInitializer warm-up of the default execution context.
            throw new IllegalStateException(
                "Java type registration attempted while the type model is sealed (during a proof "
                    + "run): " + trim(text));
        }
        parseSpecialClasses();
        LOGGER.debug("Reading {}", trim(text));
        var reader = new StringReader(text);
        var cu = unwrapParseResult("<string>", programFactory.parseCompilationUnit(reader));
        programFactory.addUserClasses(Collections.singletonList(cu));
        // transform program
        transformModel(Collections.singletonList(cu));
        return converter.processCompilationUnit(cu);
    }

    // ----- parsing libraries

    /**
     * Sets the package declaration of a compilation unit without one to the folder of its file
     * relative to the source root, and marks the unit with
     * {@link CompilationUnitMerger#PACKAGE_OF_FOLDER}. A file directly in the source root stays in
     * the unnamed package. The file name and its extension ({@code .java} or {@code .jml}) do not
     * matter.
     *
     * @param cu the compilation unit
     * @param relativePath the path of its file relative to the source root
     */
    private static void fixupPackageDeclaration(CompilationUnit cu, String relativePath) {
        if (cu.getPackageDeclaration().isPresent()) {
            return;
        }
        if (relativePath == null) {
            throw new NullPointerException();
        }
        int lastSeparator =
            Math.max(relativePath.lastIndexOf('/'), relativePath.lastIndexOf('\\'));
        if (lastSeparator == -1) {
            return;
        }
        var pkg = relativePath.substring(0, lastSeparator).replace('\\', '.').replace('/', '.');
        try {
            cu.setPackageDeclaration(pkg);
            cu.setData(CompilationUnitMerger.PACKAGE_OF_FOLDER, true);
        } catch (ParseProblemException ignored) {
            LOGGER.warn("Failed to construct a package name for the file " + relativePath
                + ", it might contain invalid characters. "
                + "Add a package declaration to the file or rename its folder");
        }
    }

    /**
     * This method loads the internal classes - also called the "boot" classes.
     * <p>
     * If the bootClassPath is set to null, it locates java classes that
     * are stored internally within the jar-file or the binary directory. The
     * JAVALANG.TXT file lists all files to be loaded.
     * <p>
     * If, however, the bootClassPath is assigned a value, this is treated
     * as a directory (not a JAR file at the moment) and all files in this
     * directory are read in. This is done using a
     * {@link DirectoryFileCollection}.
     *
     * @param fileRepo the FileRepo that provides the InputStream to resources
     * @return the compilation units
     */
    private List<CompilationUnit> parseBootClasses(FileRepo fileRepo) throws IOException {
        if (!Files.isDirectory(bootClassPath)) {
            throw new FileNotFoundException(String.format(
                "The \\bootclasspath \"%s\" does not exist or is not a directory.",
                bootClassPath));
        }
        List<Path> paths;
        try (var stream = Files.walk(bootClassPath)) {
            paths = stream.filter(it -> {
                var name = it.getFileName().toString();
                return name.endsWith(".java") || name.endsWith(".jml");
            }).sorted(Comparator.comparing(Path::toString)).collect(Collectors.toList());
        }

        List<Pair<Path, ParseResult<CompilationUnit>>> compilationUnits = paths.stream()
                .filter(Objects::nonNull)
                .map(path -> {
                    try {
                        return new Pair<>(path, parseCompilationUnit(path, fileRepo));
                    } catch (IOException e) {
                        throw new RuntimeException(e);
                    }
                }).toList();

        if (compilationUnits.stream().allMatch(it -> it.second.isSuccessful())) {
            var units = compilationUnits.stream()
                    .map(it -> {
                        var cu = it.second.getResult().get();
                        fixupPackageDeclaration(cu, bootClassPath.relativize(it.first).toString());
                        return cu;
                    })
                    .collect(Collectors.toList());
            // the merger resolves type names in the units, so the type solver has to know them
            programFactory.setBootClasses(units);
            var merged = CompilationUnitMerger.merge(units, List.of());
            processJml(merged);
            return merged;
        }

        // Collect the problems from the compilation units that failed to parse.
        // (Previously this filtered for successful units, so the actual boot-class
        // parse errors were silently dropped and an empty exception was thrown.)
        var errors = compilationUnits.stream()
                .filter(c -> !c.second.isSuccessful())
                .flatMap(c -> c.second.getProblems().stream()
                        .map(problem -> buildingIssueFromProblem(c.first.toString(), problem)))
                .collect(Collectors.toList());
        throw new BuildingExceptions(errors);
    }

    /**
     * reads compilation units that will be treated as library classes.
     * <p>
     * Proceed as follows:
     *
     * <ol>
     * <li>If "classPath" is set and contains at least one entry
     * <ol>
     * <li>read every <code>.java</code> file within the entries (directories
     * or zip files)
     * <li>read every <code>.class</code> file within the entries
     * (directories or zip files)
     * </ol>
     * <li>else read a special collection of classes that is stored internally
     * </ol>
     *
     * @param fileRepo the FileRepo for obtaining InputStreams
     * @throws IOException an exception
     * @author mulbrich
     */
    private List<CompilationUnit> parseLibraryClasses(FileRepo fileRepo) throws IOException {
        List<FileCollection> sources = new ArrayList<>();
        for (var cp : libraryPath) {
            if (cp == null) {
                continue;
            }
            if (!Files.exists(cp)) {
                throw new FileNotFoundException(String.format(
                    "The \\classpath entry \"%s\" does not exist.", cp));
            }
            if (Files.isDirectory(cp)) {
                sources.add(new DirectoryFileCollection(cp));
            } else {
                sources.add(new ZipFileCollection(cp));
            }
        }

        List<CompilationUnit> rcuList = new ArrayList<>();

        // read files
        for (FileCollection fc : sources) {
            List<Pair<String, CompilationUnit>> unitsOfSource = new ArrayList<>();
            FileCollection.Walker walker = fc.createWalker(new String[] { ".jml", ".java" });
            while (walker.step()) {
                var currentDataLocation = walker.getCurrentLocation();
                var name = walker.getCurrentLocation().toString();
                var relativeLocation = walker.getRelativeLocation();
                try (InputStream is = walker.openCurrent(fileRepo);
                        Reader isr = new InputStreamReader(is);
                        Reader f = new BufferedReader(isr)) {
                    var cu = unwrapParseResult(name,
                        programFactory.parseCompilationUnitWithoutJml(f));
                    fixupPackageDeclaration(cu, relativeLocation);
                    cu.setStorage(currentDataLocation);
                    unitsOfSource.add(new Pair<>(relativeLocation, cu));
                }
            }
            unitsOfSource.sort(Comparator.comparing(it -> it.first));
            unitsOfSource.forEach(it -> rcuList.add(it.second));
        }
        // the merger resolves type names in the units, so the type solver has to know them
        programFactory.setLibraryClasses(rcuList);
        List<CompilationUnit> merged =
            CompilationUnitMerger.merge(rcuList, programFactory.getBootClasses());
        processJml(merged);
        // after the merge, which reports a method body in a .jml file (JML RM §17.2)
        merged.forEach(cu -> removeCodeFromClasses(cu, false));
        return merged;
    }

    /*
     * removes code from a parsed compilation unit. This includes method bodies,
     * initial assignments, compile-time constants, static blocks.
     *
     * This is done for classes that are read in a classpath-context. For these
     * classes only contracts (if present) are to be considered.
     *
     * No need to inform changeHistory since the class is not yet registered.
     * Method bodies are set to null, i.e. all methods are stubs only
     *
     * TODO remove jml-model methods (or similar) also?
     * FIXME this does not work if jml set statements are last in a method
     * TODO leave it out all together?
     */
    private void removeCodeFromClasses(CompilationUnit rcu, boolean allowed) {
        VoidVisitor<Void> removeBodies = new VoidVisitorAdapter<>() {
            @Override
            public void visit(MethodDeclaration n, Void arg) {
                if (!allowed && n.getBody().isPresent()) {
                    LOGGER.warn("Method body of method {} should not be allowed: {}",
                        n.getNameAsString(),
                        rcu.getStorage().get().getPath());
                }
                n.setBody(null);
            }
        };
        rcu.accept(removeBodies, null);
    }

    /**
     * makes sure that the special classes (library classes) have been parsed
     * in.
     * <p>
     * If not parsed yet, the special classes are read in and converted.
     * This method throws only runtime exceptions for historical reasons.
     */
    public void parseSpecialClasses() {
        parseSpecialClasses(null);
    }

    /**
     * makes sure that the special classes (library classes) have been parsed
     * in.
     * <p>
     * If not parsed yet, the special classes are read in and converted.
     * This method throws only runtime exceptions for historical reasons.
     *
     * @param fileRepo the fileRepo which will store the files
     */
    public void parseSpecialClasses(FileRepo fileRepo) {
        if (mapping.setParsedSpecial())
            return;
        mapping.setParsedSpecial(true);

        mapping.setParsingLibraries(true);
        try {
            parseBootClasspath(fileRepo);
            parseLibraryPaths(fileRepo);

            // Make sure some required types are registered
            for (var type : ResolvedPrimitiveType.values()) {
                typeConverter.getKeYJavaType(type);
            }
            typeConverter.getKeYJavaType(NullType.INSTANCE);
            typeConverter.getKeYJavaType(ResolvedVoidType.INSTANCE);
        } catch (IOException e) {
            // The special classes were not fully parsed: do not leave the model marked as
            // "parsed" (see the RuntimeException branch below for why).
            mapping.setParsedSpecial(false);
            throw new RuntimeException(e);
        } catch (RuntimeException | Error e) {
            // Parsing the special (boot/library) classes failed - e.g. because one of the
            // stub files under JavaRedux (or a \bootclasspath/\classpath entry) does not
            // parse. We must NOT keep parsedSpecial == true here: otherwise the half-built
            // Java model is silently reused, subsequent calls return early (line above),
            // and every later type lookup - java.lang.Math in the float rules, user types,
            // ... - fails with a misleading "cannot be found" that hides the real parse
            // error. Reset the flag and let the actual failure (which points at the
            // offending stub file) propagate.
            mapping.setParsedSpecial(false);
            throw e;
        } finally {
            mapping.setParsingLibraries(false);
        }
    }

    private void parseLibraryPaths(FileRepo fileRepo) throws IOException {
        LOGGER.debug("Parsing library classes");
        var libraryClasses = parseLibraryClasses(fileRepo);
        programFactory.setLibraryClasses(libraryClasses);
        LOGGER.debug("Finished parsing library classes");

        transformModel(libraryClasses);

        /*
         * dynamicallyCreatedCompilationUnits = keySourceInfo.getCreatedStubClasses();
         * specialClasses.addAll(dynamicallyCreatedCompilationUnits);
         */

        for (CompilationUnit cu : libraryClasses) {
            converter.processCompilationUnit(cu);
        }
        LOGGER.debug("Finished processing library classes");
    }

    private void parseBootClasspath(FileRepo fileRepo) throws IOException {
        LOGGER.debug("Parsing internal classes from {}", bootClassPath);
        var bootClasses = parseBootClasses(fileRepo);

        programFactory.setBootClasses(bootClasses);
        LOGGER.debug("Finished parsing internal classes");

        transformModel(bootClasses);
        // Process java.lang.Object first (needed to construct array classes like int[]
        var object = bootClasses.stream()
                .filter(b -> b.getPrimaryType()
                        .map(t -> t.getFullyQualifiedName().orElseThrow()
                                .equals(TypeSolver.JAVA_LANG_OBJECT))
                        .orElse(false))
                .findFirst()
                .orElse(null);

        // converter.processCompilationUnit(object);
        var obj = typeConverter.getObjectType();
        assert obj != null && obj.getJavaType() != null : "java.lang.Object has to be available";

        for (final CompilationUnit cu : bootClasses) {
            if (cu == object) {
                continue;
            }
            converter.processCompilationUnit(cu);
        }
        LOGGER.debug("Finished processing internal classes");
    }

    /**
     * Transform a list of compilation units.
     * <p>
     * Once a compilation unit has been parsed in and prior to converting it to
     * the KeY structures, several transformations have to be performed upon it.
     * <p>
     * You can add your own Transformation here. Make sure it is in the correct
     * order.
     *
     * @param cUnits a list of compilation units, not null.
     */
    protected void transformModel(List<CompilationUnit> cUnits) {
        registerJmlDatatypes(cUnits);
        // weigl: Exclude java fragments for speed-up:
        // These fragments are boring: No JML, no constructors, no initializer. And therefore
        // no need for pre-transformation.
        cUnits = cUnits.stream().filter(
            it -> !it.getType(0).getNameAsString().equals(JavaInfo.DEFAULT_EXECUTION_CONTEXT_CLASS))
                .collect(Collectors.toList());
        KeYJavaPipeline pipeline = KeYJavaPipeline.createDefault(createPipelineServices(cUnits));
        pipeline.apply();
    }


    /**
     * The rendered KeY declaration text of the JML datatypes registered while the classes were
     * converted, or {@code null} if no datatype was registered yet. {@code SLEnvInput} reads it to
     * add the derived datatype taclets without re-declaring the sorts and functions.
     */
    private @Nullable String jmlDatatypeDeclarations;

    /**
     * Returns the rendered JML datatype declarations of this problem.
     *
     * @return the KeY declaration text, or {@code null} if no datatype was registered
     */
    public @Nullable String getJmlDatatypeDeclarations() {
        return jmlDatatypeDeclarations;
    }

    /**
     * Registers the JML {@code \datatype} declarations of the given units early enough that Java
     * declarations and quantifier binders typed with a datatype can be converted: sorts and
     * constructor/selector/function symbols are added to the namespaces, and the type names are
     * registered as sort-backed logic types (JMLTK_GAPS §28). The derived datatype taclets are
     * read later by {@code SLEnvInput}, which only loads the same declaration text's taclets then.
     */
    private void registerJmlDatatypes(List<CompilationUnit> cUnits) {
        var datatypes = de.uka.ilkd.key.speclang.jml.translation.JmlDatatypes.collect(cUnits);
        if (datatypes.isEmpty()) {
            return;
        }
        String text =
            de.uka.ilkd.key.speclang.jml.translation.JmlDatatypes.toKeyDeclarations(datatypes);
        de.uka.ilkd.key.speclang.jml.translation.JmlDatatypes.dropTypeArguments(cUnits, datatypes);
        // SLEnvInput adds the derived datatype taclets from the same text; it must see it even if
        // the declarations were already loaded by an earlier preparation of these services.
        jmlDatatypeDeclarations = text;
        // The declarations may already be present (the initial configuration is prepared more
        // than once for the same services); re-declaring them would be a duplicate definition.
        boolean alreadyDeclared = text.isEmpty() || services.getNamespaces().sorts()
                .lookup(new org.key_project.logic.Name(datatypes.get(0).name())) != null;
        if (!alreadyDeclared) {
            try {
                new de.uka.ilkd.key.nparser.KeyIO(services, services.getNamespaces())
                        .load(text).parseFile().loadDeclarations()
                        .loadSndDegreeDeclarations();
            } catch (java.io.IOException e) {
                throw new IllegalStateException(
                    "Cannot register the JML datatype declarations:\n" + text, e);
            }
        }
        for (var datatype : datatypes) {
            var sort = services.getNamespaces().sorts()
                    .lookup(new org.key_project.logic.Name(datatype.name()));
            if (sort != null) {
                services.registerLogicType(datatype.name(), new KeYJavaType(sort));
            }
        }
    }

    // ----- methods dealing with blocks.

    /**
     * wraps a RECODER StatementBlock in a method
     * <p>
     * it is wrapped in a method called
     * <code>&lt;virtual_method_for_parsing&gt;</code>.
     *
     * @param block the StatementBlock to wrap
     * @return the enclosing MethodDeclaration
     */
    protected MethodDeclaration embedBlock(BlockStmt block) {
        MethodDeclaration mdecl = new MethodDeclaration(new NodeList<>(), new VoidType(),
            "$virtual_method_for_parsing");
        mdecl.setBody(block);
        return mdecl;
    }

    /**
     * wraps a RECODER MethodDeclaration in a class
     *
     * @param mdecl the declaration.MethodDeclaration to wrap
     * @param context the declaration.ClassDeclaration where the method
     *        has to be embedded
     * @return the enclosing declaration.ClassDeclaration
     */
    protected ClassOrInterfaceDeclaration embedMethod(MethodDeclaration mdecl,
            JPContext context) {
        ClassOrInterfaceDeclaration classContext = context.classContext();
        classContext.addMember(mdecl);
        /*
         * for (int i = 0, sz = memberList.size(); i < sz; i++) {
         * if (memberList.get(i) instanceof MethodDeclaration) {
         * MethodDeclaration olddecl =
         * (MethodDeclaration) memberList.get(i);
         * if (olddecl.getName().equals(mdecl.getName())) {
         * memberList.remove(i);
         * }
         * }
         * }
         */
        return classContext;
    }

    /**
     * creates an empty RECODER compilation unit with a temporary name.
     *
     * @return the new CompilationUnit
     */
    public JPContext createEmptyContext() {
        var classContext = interactClassDecl();
        var cu = new CompilationUnit(null, new NodeList<>(), new NodeList<>(classContext), null);
        getSymbolResolver().inject(cu);
        return new JPContext(classContext, cu);
    }

    /**
     * create a new Context with a temporary name and make a list of variables
     * visible from within.
     *
     * @param vars a list of variables
     * @return a newly created context.
     */
    protected JPContext createContext(Iterable<IProgramVariable> vars) {
        var classContext = interactClassDecl();
        addProgramVariablesToClassContext(classContext, vars);
        var cu = new CompilationUnit(null, new NodeList<>(), new NodeList<>(classContext), null);
        getSymbolResolver().inject(cu);
        return new JPContext(classContext, cu);
    }

    /**
     * add a list of variables to a context
     *
     * @param classContext context to add to
     * @param vars vars to add
     */
    private void addProgramVariablesToClassContext(ClassOrInterfaceDeclaration classContext,
            Iterable<IProgramVariable> vars) {
        Set<String> names = new HashSet<>();

        for (IProgramVariable var : vars) {
            if (names.contains(var.name().toString())) {
                continue;
            }
            names.add(var.name().toString());

            if (var.getKeYJavaType() == null) {
                /// The program variable "variant" introduced to prove loop termination has sort
                /// "any" and, hence, no type. Parsing modalities fails on branches on which the
                /// variable exists. Therefore, it seems better to silently ignore such program
                /// variables (not making them accessible) rather than to throw an exception.
                /// MU 01.2019
                // throw new IllegalArgumentException("Variable " + var + " has no type");
                continue;
            }

            Type javaType = var.getKeYJavaType().getJavaType();
            if (javaType == null) {
                continue;
            }

            var existingSpec = lookupVarSpec(var);
            FieldSpecification keySpec;
            VariableDeclarator spec;
            if (existingSpec != null) {
                keySpec = (FieldSpecification) existingSpec;
                spec = (VariableDeclarator) Objects.requireNonNull(mapping.nodeFromKeY(keySpec));
            } else {
                keySpec = new FieldSpecification(var);
                spec = new VariableDeclarator(keyType2JPType(javaType),
                    var.name().toString());
                mapping.put(spec, keySpec);
            }

            var field = new FieldDeclaration(new NodeList<>(), spec);
            classContext.addMember(field);

            var keyField = new de.uka.ilkd.key.java.ast.declaration.FieldDeclaration(
                new Modifier[0],
                new TypeRef(var.getKeYJavaType()),
                new FieldSpecification[] { keySpec },
                false);

            mapping.put(field, keyField);
        }
    }

    /**
     * look up in the mapping the variable specification for a program variable.
     * <p>
     * used by addProgramVariablesToClassContext
     */
    @Nullable
    private VariableSpecification lookupVarSpec(IProgramVariable pv) {
        for (final Object o : mapping.elemsKeY()) {
            if ((o instanceof VariableSpecification)
                    && ((VariableSpecification) o).getProgramVariable() == pv) {
                return (VariableSpecification) o;
            }
        }
        return null;
    }

    /**
     * given a key type, construct a java parser type reference from it.
     *
     * @param type non-null type
     * @return a freshly created type reference to the given type.
     */
    private com.github.javaparser.ast.type.Type keyType2JPType(Type type) {
        try {
            var p = PrimitiveType.Primitive.valueOf(type.getFullName().toUpperCase());
            return new PrimitiveType(p);
        } catch (IllegalArgumentException e) {
            if (type instanceof ArrayType ad) {
                return new com.github.javaparser.ast.type.ArrayType(
                    keyType2JPType(ad.getBaseType().getKeYJavaType().getJavaType()));
            }
            var name = type.getFullName();
            ClassOrInterfaceType scope = null;
            while (name.contains(".")) {
                int firstDotIdx = name.indexOf(".");
                String pkg = name.substring(0, firstDotIdx);
                name = name.substring(firstDotIdx + 1);
                scope = new ClassOrInterfaceType(scope, pkg);
            }
            return new ClassOrInterfaceType(scope, name);
        }
    }

    /**
     * parses a given JavaBlock using the context to determine the right
     * references and returns a statement block of recoder.
     *
     * @param input a String describing a java block
     * @param context CompilationUnit in which the block has to be
     *        interpreted
     * @return the parsed and resolved recoder statement block
     */
    Node parseBlock(String input, JPContext context) {
        // ensure bootclasspath/classpath are read (needed for resolution in modalities in taclets)
        parseSpecialClasses(fileRepo);

        // TODO javaparser change grammar of the parser to allow blocks without context information
        // Context-block
        Node original;
        BlockStmt block;
        if (input.contains("..") || input.contains("...")) {
            // TODO weigl further elaborate the situation, how to work with contexts provided?
            var b = unwrapParseResult("memory:/", programFactory.parseContextBlock(input));
            original = b;
            block = new BlockStmt(b.getStatements());
        } else { // Simple Java-block
            block = unwrapParseResult("memory:/", programFactory.parseStatementBlock(input));
            original = block;
        }
        // TODO javaparser result unused
        embedMethod(embedBlock(block), context);
        // normalise constant string expressions
        new ConstantStringExpressionEvaluator(createPipelineServices())
                .apply(context.classContext());
        if (block != original) {
            var csb = (KeyContextStatementBlock) original;
            csb.setStatements(block.getStatements());
        }
        return original;
    }

    private TransformationPipelineServices createPipelineServices() {
        return createPipelineServices(new ArrayList<>(0));
    }

    private TransformationPipelineServices createPipelineServices(List<CompilationUnit> cUnits) {
        TransformationPipelineServices.TransformerCache cache =
            new TransformationPipelineServices.TransformerCache(cUnits);
        return new TransformationPipelineServices(programFactory, cache);
    }


    /**
     * parses a given JavaBlock using the context to determine the right
     * references
     *
     * @param block a String describing a java block
     * @param context CompilationUnit in which the block has to be
     *        interprested
     * @param allowSchemaJava if parameter is non-null SchemaJava is allowed and the namespace is
     *        used to resolve symbols
     * @return the parsed and resolved JavaBlock
     */
    public JavaBlock readBlock(String block, JPContext context,
            Namespace<SchemaVariable> allowSchemaJava) {
        var sb = parseBlock(block, context);
        if (allowSchemaJava == null && containsSchemaJava(sb)) {
            throw new RuntimeException("SchemaJava unexpected in the given block");
        }
        var f = JavaBlock
                .createJavaBlock((StatementBlock) getConverter(allowSchemaJava).process(sb));
        // JavaLogger.print(block, f);
        return f;
    }

    private boolean containsSchemaJava(Node node) {
        return node.stream().anyMatch(it -> isSchemaJavaNode(node));
    }

    /**
     * A SchemaJava node is a node that represents a schema variable,e.g., {@code #s}.
     * We exploit the naming convention inside key-javaparser.
     *
     * @param node the node
     * @return true if type name of the node matches "Key*SV".
     */
    private boolean isSchemaJavaNode(@NonNull Node node) {
        String typeName = node.getMetaModel().getTypeName();
        return typeName.startsWith("Key") && typeName.endsWith("SV");
    }

    /**
     * parses a given JavaBlock using the context to determine the right
     * references using an empty context
     *
     * @param block a String describing a java block
     * @param allowSchemaJava if parameter is non-null SchemaJava is allowed and the namespace is
     *        used to resolve symbols
     * @return the parsed and resolved JavaBlock
     */
    public JavaBlock readBlockWithEmptyContext(String block,
            @Nullable Namespace<SchemaVariable> allowSchemaJava) {
        return readBlock(block, createEmptyContext(), allowSchemaJava);
    }

    /**
     * parses a given JavaBlock using a namespace to determine the right
     * references using an empty context. The variables of the namespace are
     * used to create a new class context
     *
     * @param allowSchemaJava if parameter is non-null SchemaJava is allowed and the namespace is
     *        used to resolve symbols
     * @param s a String describing a java block
     * @return the parsed and resolved JavaBlock
     */
    public JavaBlock readBlockWithProgramVariables(Namespace<IProgramVariable> variables, String s,
            Namespace<SchemaVariable> allowSchemaJava) {
        ImmutableList<IProgramVariable> pvs = ImmutableList.nil();
        for (IProgramVariable n : variables.allElements()) {
            if (n instanceof ProgramVariable) {
                pvs = pvs.append(n); // preserve the order (nested namespaces!)
            }
        }
        return readBlock(s, createContext(pvs), allowSchemaJava);
    }

    public JavaBlock readBlockWithProgramVariables(String java) {
        JPContext context =
            createContext(services.getNamespaces().programVariables().allElements());
        return readBlock(java, context, null);
    }

    /**
     * make a new classdeclaration with a temporary name.
     * <p>
     * The name is a unique implicit identifier.
     *
     * @return a newly created recoder ClassDeclaration with a unique name
     */
    private ClassOrInterfaceDeclaration interactClassDecl() {
        return new CompilationUnit("$virtual_package_for_parsing")
                .addClass("$virtual_class_for_parsing" + INTERACT_COUNTER.incrementAndGet());
    }

    // ----- helpers

    /**
     * reduce the size of a string to a maximum of 150 characters. Introduces
     * ellipses [...]
     */
    private static String trim(String s) {
        if (s.length() > 150)
            return s.substring(0, 150 - 5) + "[...]";
        return s;
    }

    // ----- error handling

    /**
     * Returns the user classes parsed for this problem (in load order).
     */
    public List<CompilationUnit> getUserClasses() {
        return programFactory.getUserClasses();
    }

    public JavaParserFactory getProgramFactory() {
        return programFactory;
    }

    @NonNull
    public JavaSymbolSolver getSymbolResolver() {
        return programFactory.getSymbolSolver();
    }

    /*
     * public record LibraryFileParsingIssue(Path path, List<BuildingIssue> issues) {
     * }
     *
     * public static final class LibraryParsingException extends RuntimeException {
     * private final List<LibraryFileParsingIssue> issues;
     *
     * public LibraryParsingException(List<LibraryFileParsingIssue> issues) {
     * super("Parsing library classes failed");
     * this.issues = issues;
     * }
     *
     * public List<LibraryFileParsingIssue> getIssues() {
     * return issues;
     * }
     * }
     */
}
