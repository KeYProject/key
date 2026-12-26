/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.plugins.javac;

import java.io.*;
import java.net.URI;
import java.net.URISyntaxException;
import java.nio.charset.Charset;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.*;
import java.util.concurrent.CompletableFuture;
import java.util.stream.Collectors;
import javax.tools.*;

import de.uka.ilkd.key.gui.PositionedIssueString;
import de.uka.ilkd.key.java.JavaService;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.util.KeYResourceManager;

import org.key_project.util.Streams;
import org.key_project.util.java.JavaLauncher;
import org.key_project.util.parsing.Location;
import org.key_project.util.parsing.Position;

import org.antlr.v4.runtime.CharStreams;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * This facade checks whether the Java program to be verified is compilable using <code>javac</code>
 * via
 * the {@link JavaCompiler} class .
 * <p>
 * For setting up <code>javac</code> it uses the KeY project information about the bootpath and
 * classpath.
 * <p>
 * Checking the target Java code can be enabled / disabled by providing the property
 * <code>-PKEY_JAVAC_DISABLE=true</code> / <code>-PKEY_JAVAC_DISABLE=false</code> on startup of KeY.
 *
 * @author Alexander Weigl
 * @version 1 (14.10.22)
 */
@NullMarked
public class JavaCompilerCheckFacade {
    private JavaCompilerCheckFacade() {
        /* This utility class should not be instantiated */
    }

    private static final Logger LOGGER = LoggerFactory.getLogger(JavaCompilerCheckFacade.class);

    /**
     * This main method be exclusively used by `checkExternally` to perform javac checks
     */
    public static void main(String[] args) {
        try (var input = new InputStreamReader(System.in)) {
            Configuration params = Configuration.load(CharStreams.fromReader(input));

            var settings = new JavacSettings();
            settings.readSettings(params);

            String bootClassPathValue = params.getString("bootClassPath");
            if (bootClassPathValue == null) {
                // the calling process always provides the boot class path
                throw new NullPointerException("No boot class path available.");
            }
            String javaPathValue = params.getString("javaPath");
            if (javaPathValue == null) {
                // the calling process always provides the java path
                throw new NullPointerException("No java path available.");
            }
            List<PositionedIssueString> result = check(
                Paths.get(bootClassPathValue),
                params.getStringList("classPath").stream().map(Paths::get).toList(),
                Paths.get(javaPathValue), settings).get();

            var out = new Configuration();
            out.set("messages",
                result.stream().map(it -> {
                    var map = Map.of(
                        "message", it.text,
                        "kind", it.getKind().toString(),
                        "line", it.location.getPosition().line(),
                        "column", it.location.getPosition().column(),
                        "additionalInfo", it.getAdditionalInfo());
                    final var fileUri = it.location.fileUri();
                    if (fileUri != null) {
                        map = new TreeMap<>(map);
                        map.put("fileUri", fileUri.toString());
                    }
                    return map;
                }).toList());

            // send the data over stderr to not interfere with the log messages
            Writer writer = new OutputStreamWriter(System.err);
            out.save(writer, null);
            writer.close();
        } catch (Exception e) {
            LOGGER.error("Error during execution.", e);
        }
    }

    /**
     * initiates the compilation check on the target Java source (the Java program to be verified)
     * in a separate process (with another java runtime)
     *
     * <p>
     * A diagnostic without a file reports a {@code null} file URI, which is materialized as the
     * location's {@code null} URI; the location model declares a non-null URI while a missing
     * file is the documented value for source-less diagnostics, suppressed with a scoped key.
     *
     * @param bootClassPath the {@link Path} referring to the path containing the core Java classes
     * @param classPath the {@link List} of {@link Path}s referring to the directory that make up
     *        the target Java programs classpath
     * @param javaPath the {@link Path} to the source of the target Java program
     * @param settings the {@link JavacSettings} that describe what other options the compiler
     *        should be called with
     * @return future providing the list of diagnostics
     */
    @SuppressWarnings("argument.type.incompatible")
    public static @NonNull CompletableFuture<List<PositionedIssueString>> checkExternally(
            @Nullable Path bootClassPath, List<Path> classPath, Path javaPath,
            JavacSettings settings) {
        if (Boolean.getBoolean("KEY_JAVAC_DISABLE")) {
            LOGGER.info("Javac check is disabled by system property -PKEY_JAVAC_DISABLE");
            return CompletableFuture.completedFuture(Collections.emptyList());
        }
        LOGGER.info(
            "External Javac check is triggered. To disable use property -PKEY_JAVAC_DISABLE=true");
        var params = new Configuration();
        params.set("bootClassPath", Objects.toString(bootClassPath));
        params.set("classPath",
            classPath.stream().map(Path::toAbsolutePath).map(Path::toString).toList());
        params.set("javaPath", Objects.toString(javaPath));
        settings.writeSettings(params);

        String classpath = System.getProperty("java.class.path");
        String path = JavaLauncher.javaExecutable();
        ProcessBuilder processBuilder =
            new ProcessBuilder(path,
                "--add-exports", "jdk.compiler/com.sun.tools.javac.api=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.code=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.file=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.main=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.model=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.processing=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.tree=ALL-UNNAMED",
                "--add-exports", "jdk.compiler/com.sun.tools.javac.util=ALL-UNNAMED",
                "--add-opens", "jdk.compiler/com.sun.tools.javac.comp=ALL-UNNAMED",
                "-cp",
                classpath,
                JavaCompilerCheckFacade.class.getCanonicalName());
        return CompletableFuture.supplyAsync(() -> {
            try {
                var process = processBuilder.start();
                params.save(process.outputWriter(), null);
                process.outputWriter().close();

                // the KeY logging messages from `process` (currently not used)
                String logs = Streams.toString(process.getInputStream());
                Configuration messages =
                    Configuration.load(CharStreams.fromStream(process.getErrorStream()));
                process.waitFor();

                List<?> messageObjects = messages.getList("messages");
                if (messageObjects == null) {
                    // the checked process always reports its diagnostic messages
                    throw new NullPointerException("No messages available.");
                }
                return messageObjects.stream()
                        .map(msgObj -> {
                            Configuration msg = (Configuration) msgObj;
                            if (msg == null) {
                                // the reported message list contains only configurations
                                throw new NullPointerException(
                                    "No message configuration available.");
                            }
                            String issueText = msg.getString("message");
                            if (issueText == null) {
                                // each reported message carries a text
                                throw new NullPointerException("No message text available.");
                            }
                            String additionalInfo = msg.getString("additionalInfo");
                            if (additionalInfo == null) {
                                // each reported message carries additional info
                                throw new NullPointerException("No additional info available.");
                            }
                            String kindString = msg.getString("kind");
                            if (kindString == null) {
                                // each reported message carries a kind
                                throw new NullPointerException("No message kind available.");
                            }
                            String fileUriValue = msg.getString("fileUri");
                            return new PositionedIssueString(
                                msg.getString("message"),
                                new Location(
                                    fileUriValue == null ? (URI) null : URI.create(fileUriValue),
                                    msg.getInt("line") == -1 || msg.getInt("column") == -1
                                            ? Position.UNDEFINED
                                            : Position.newOneBased(
                                                msg.getInt("line"),
                                                msg.getInt("column"))),
                                additionalInfo,
                                PositionedIssueString.Kind.valueOf(kindString));
                        }).toList();
            } catch (IOException | InterruptedException e) {
                throw new RuntimeException(e);
            }
        });
    }

    /**
     * initiates the compilation check on the target Java source (the Java program to be verified)
     *
     * <p>
     * A diagnostic without a file reports a {@code null} file URI, which is materialized as the
     * location's {@code null} URI; the location model declares a non-null URI while a missing
     * file is the documented value for source-less diagnostics, suppressed with a scoped key.
     *
     * @param bootClassPath the {@link Path} referring to the path containing the core Java classes
     * @param classPath the {@link List} of {@link Path}s referring to the directory that make up
     *        the target Java programs classpath
     * @param javaPath the {@link Path} to the source of the target Java program
     * @param settings the {@link JavacSettings} that describe what other options the compiler
     *        should be called with
     * @return future providing the list of diagnostics
     */
    @SuppressWarnings("argument.type.incompatible")
    public static @NonNull CompletableFuture<List<PositionedIssueString>> check(
            @Nullable Path bootClassPath, List<Path> classPath, Path javaPath,
            JavacSettings settings) {
        if (Boolean.getBoolean("KEY_JAVAC_DISABLE")) {
            LOGGER.info("Javac check is disabled by system property -PKEY_JAVAC_DISABLE");
            return CompletableFuture.completedFuture(Collections.emptyList());
        }
        LOGGER.info("Javac check is triggered. To disable use property -PKEY_JAVAC_DISABLE=true");

        DiagnosticCollector<JavaFileObject> diagnostics = new DiagnosticCollector<>();
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();

        if (compiler == null) {
            LOGGER.info("Javac is not available in current java runtime. Javac check skipped");
            return CompletableFuture.completedFuture(Collections.emptyList());
        }

        JavaFileManagerDelegate fileManager =
            new JavaFileManagerDelegate(
                compiler.getStandardFileManager(
                    diagnostics, Locale.ENGLISH, Charset.defaultCharset()));

        StringWriter output = new StringWriter();

        // gather configured bootstrap classpath and regular classpath
        List<String> options = new ArrayList<>();

        if (settings.getUseProcessors()) {
            String newlineClassPath = settings.getClassPaths();
            List<Path> processorClassPath =
                Arrays.asList(newlineClassPath.split(System.lineSeparator()))
                        .stream()
                        .filter(s -> !s.isBlank())
                        .map(Paths::get)
                        .toList();

            if (!processorClassPath.isEmpty()) {
                classPath = new ArrayList<>(classPath);
                classPath.addAll(processorClassPath);
            }

            List<String> processors =
                Arrays.asList(settings.getProcessors().split(System.lineSeparator()))
                        .stream()
                        .filter(s -> !s.isBlank())
                        .toList();

            if (!processors.isEmpty()) {
                options.add("-processor");
                options.add(processors.stream().collect(Collectors.joining(",")));
            }
        }

        if (bootClassPath != null) {
            // options.add("-bootclasspath");
            // options.add(bootClassPath.toAbsolutePath().toString());
            LOGGER.info("The \"bootclasspath\" Option is set but not supported.");
        }

        if (classPath != null && !classPath.isEmpty()) {
            options.add("-classpath");
            options.add(
                classPath.stream().map(Path::toAbsolutePath)
                        .map(Objects::toString)
                        .collect(Collectors.joining(":")));
        }

        ArrayList<Path> files = new ArrayList<>();
        if (Files.isDirectory(javaPath)) {
            try (var s = Files.walk(javaPath)) {
                s.filter(f -> !Files.isDirectory(f))
                        .filter(f -> {
                            Path fileName = f.getFileName();
                            return fileName != null && fileName.toString().endsWith(".java");
                        })
                        .forEachOrdered(files::add);
            } catch (IOException e) {
                LOGGER.info("", e);
            }
        } else {
            files.add(javaPath);
        }

        URI jarUri = null;
        try {
            var resourceFile = KeYResourceManager.getManager()
                    .getResourceFile(JavaService.class, Services.getReduxPath().toString());
            if (resourceFile != null) {
                jarUri = resourceFile.toURI();
            }
        } catch (URISyntaxException e) {
            LOGGER.info("{}", e);
        }

        // Here we link the universe annotations to the java compiler. This is required
        // since it would otherwise not be able to find the annotations and would error
        // out.
        if (jarUri != null) {
            Path path = Path.of(jarUri).resolve("universe/qual");
            List<String> universeFiles =
                List.of("Rep.java", "Peer.java", "RepOnly.java", "Dom.java", "Payload.java");
            universeFiles.forEach(f -> files.add(path.resolve(f)));
        }

        Iterable<? extends JavaFileObject> compilationUnits =
            fileManager.getJavaFileObjects(files.toArray(new Path[0]));

        LOGGER.info(
            "running Javac check with following\n\toptions: {},\n\tcompilation units: {},",
            options, compilationUnits);

        JavaCompiler.CompilationTask task = compiler.getTask(output, fileManager, diagnostics,
            options, new ArrayList<>(), compilationUnits);

        return CompletableFuture.supplyAsync(() -> {
            long start = System.currentTimeMillis();
            var b = task.call();
            LOGGER.info("Javac check took {} ms.", System.currentTimeMillis() - start);
            for (Diagnostic<? extends JavaFileObject> diagnostic : diagnostics.getDiagnostics()) {
                LOGGER.info("{}", diagnostic);
            }
            return diagnostics.getDiagnostics().stream().map(
                it -> new PositionedIssueString(
                    it.getMessage(Locale.ENGLISH),
                    new Location(
                        it.getSource() == null
                                ? (URI) null
                                : fileManager.asPath(it.getSource()).toFile().toPath().toUri(),
                        it.getPosition() != Diagnostic.NOPOS
                                ? Position.newOneBased((int) it.getLineNumber(),
                                    (int) it.getColumnNumber())
                                : Position.UNDEFINED),
                    it.getCode() + " " + it.getKind()))
                    .collect(Collectors.toList());
        });
    }
}


/**
 * Wrapper around a {@link StandardJavaFileManager} that returns a dummy output for
 * class files ({@link #getJavaFileForOutput(Location, String, JavaFileObject.Kind, FileObject)}.
 * Every other request is delegated to the provided file manager.
 *
 * @author Alexander Weigl
 */
@NullMarked
class JavaFileManagerDelegate implements StandardJavaFileManager {
    /**
     * The file manager most calls are delegated to.
     */
    private final StandardJavaFileManager fileManager;

    /**
     * Construct a new wrapper.
     *
     * @param jfm file manager
     */
    public JavaFileManagerDelegate(StandardJavaFileManager jfm) {
        this.fileManager = jfm;
    }

    @Override
    public boolean isSameFile(FileObject a, FileObject b) {
        return fileManager.isSameFile(a, b);
    }

    @Override
    public Iterable<? extends JavaFileObject> getJavaFileObjectsFromFiles(
            Iterable<? extends File> files) {
        return fileManager.getJavaFileObjectsFromFiles(files);
    }

    @Override
    @Deprecated(since = "13")
    public Iterable<? extends JavaFileObject> getJavaFileObjectsFromPaths(
            Iterable<? extends Path> paths) {
        return fileManager.getJavaFileObjectsFromPaths(paths);
    }

    @Override
    public Iterable<? extends JavaFileObject> getJavaFileObjects(File... files) {
        return fileManager.getJavaFileObjects(files);
    }

    @Override
    public Iterable<? extends JavaFileObject> getJavaFileObjects(Path... paths) {
        return fileManager.getJavaFileObjects(paths);
    }

    @Override
    public Iterable<? extends JavaFileObject> getJavaFileObjectsFromStrings(
            Iterable<String> names) {
        return fileManager.getJavaFileObjectsFromStrings(names);
    }

    @Override
    public Iterable<? extends JavaFileObject> getJavaFileObjects(String... names) {
        return fileManager.getJavaFileObjects(names);
    }

    @Override
    public void setLocation(Location location, Iterable<? extends File> files) throws IOException {
        fileManager.setLocation(location, files);
    }

    @Override
    public void setLocationFromPaths(Location location, Collection<? extends Path> paths)
            throws IOException {
        fileManager.setLocationFromPaths(location, paths);
    }

    @Override
    public void setLocationForModule(Location location, String moduleName,
            Collection<? extends Path> paths) throws IOException {
        fileManager.setLocationForModule(location, moduleName, paths);
    }

    @Override
    public Iterable<? extends File> getLocation(Location location) {
        return fileManager.getLocation(location);
    }

    @Override
    public Iterable<? extends Path> getLocationAsPaths(Location location) {
        return fileManager.getLocationAsPaths(location);
    }

    @Override
    public Path asPath(FileObject file) {
        return fileManager.asPath(file);
    }

    @Override
    public void setPathFactory(PathFactory f) {
        fileManager.setPathFactory(f);
    }

    @Override
    public ClassLoader getClassLoader(Location location) {
        return fileManager.getClassLoader(location);
    }

    @Override
    public Iterable<JavaFileObject> list(Location location, String packageName,
            Set<JavaFileObject.Kind> kinds, boolean recurse) throws IOException {
        return fileManager.list(location, packageName, kinds, recurse);
    }

    @Override
    public String inferBinaryName(Location location, JavaFileObject file) {
        return fileManager.inferBinaryName(location, file);
    }

    @Override
    public boolean handleOption(String current, Iterator<String> remaining) {
        return fileManager.handleOption(current, remaining);
    }

    @Override
    public boolean hasLocation(Location location) {
        return fileManager.hasLocation(location);
    }

    @Override
    public JavaFileObject getJavaFileForInput(Location location, String className,
            JavaFileObject.Kind kind) throws IOException {
        return fileManager.getJavaFileForInput(location, className, kind);
    }

    @Override
    public JavaFileObject getJavaFileForOutput(Location location, String className,
            JavaFileObject.Kind kind, FileObject sibling) throws IOException {
        if (kind == JavaFileObject.Kind.CLASS && location == StandardLocation.CLASS_OUTPUT) {
            // do not save compiled .class files on disk
            try {
                return new IgnoreOutputJavaFileObject(className, kind);
            } catch (URISyntaxException e) {
                throw new RuntimeException(e);
            }
        }
        return fileManager.getJavaFileForOutput(location, className, kind, sibling);
    }

    @Override
    public FileObject getFileForInput(Location location, String packageName, String relativeName)
            throws IOException {
        return fileManager.getFileForInput(location, packageName, relativeName);
    }

    @Override
    public FileObject getFileForOutput(Location location, String packageName, String relativeName,
            FileObject sibling) throws IOException {
        return fileManager.getFileForOutput(location, packageName, relativeName, sibling);
    }

    @Override
    public void flush() throws IOException {
        fileManager.flush();
    }

    @Override
    public void close() throws IOException {
        fileManager.close();
    }

    @Override
    public Location getLocationForModule(Location location, String moduleName) throws IOException {
        return fileManager.getLocationForModule(location, moduleName);
    }

    @Override
    public Location getLocationForModule(Location location, JavaFileObject fo) throws IOException {
        return fileManager.getLocationForModule(location, fo);
    }

    @Override
    public <S extends @Nullable Object> ServiceLoader<S> getServiceLoader(Location location,
            Class<S> service) throws IOException {
        return fileManager.getServiceLoader(location, service);
    }

    @Override
    public String inferModuleName(Location location) throws IOException {
        return fileManager.inferModuleName(location);
    }

    @Override
    public Iterable<Set<Location>> listLocationsForModules(Location location) throws IOException {
        return fileManager.listLocationsForModules(location);
    }

    @Override
    public boolean contains(Location location, FileObject fo) throws IOException {
        return fileManager.contains(location, fo);
    }

    @Override
    public int isSupportedOption(String option) {
        return fileManager.isSupportedOption(option);
    }
}


/**
 * Java file object that ignores all writes.
 *
 * @author Alexander Weigl
 */
@NullMarked
class IgnoreOutputJavaFileObject extends SimpleJavaFileObject {
    public IgnoreOutputJavaFileObject(final String name, Kind kind) throws URISyntaxException {
        super(new URI("memory://" + name + ".class"), kind);
    }

    // ignore written class output
    @Override
    public OutputStream openOutputStream() {
        return OutputStream.nullOutputStream();
    }
}
