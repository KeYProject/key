/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.io.consistency;

import java.io.*;
import java.net.JarURLConnection;
import java.net.URISyntaxException;
import java.net.URL;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Comparator;
import java.util.HashMap;
import java.util.Objects;
import java.util.stream.Stream;

import de.uka.ilkd.key.settings.GeneralSettings;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 * This class uses a temporary directory as a store for the proof-relevant files.
 *
 * @author Wolfram Pfeifer
 */
@NullMarked
public final class DiskFileRepo extends AbstractFileRepo {
    private static final Logger LOGGER = LoggerFactory.getLogger(DiskFileRepo.class);

    /**
     * The temporary directory used as a cache.
     */
    private @Nullable Path tmpDir;

    /**
     * Stores for each requested path the mapping to its concrete path in repo. Key and value paths
     * are absolute, and even more, they are real paths.
     */
    private HashMap<Path, Path> map = new HashMap<>();

    /**
     * Initializes a new empty DiskFileRepo. This creates a new temporary directory.
     *
     * @param proofName
     *        name of the proof (used in the naming of the temporary directory)
     * @throws IOException
     *         if an I/O error occurs, e.g. the user has not the right to create the new
     *         temporary directory
     */
    public DiskFileRepo(String proofName) throws IOException {
        tmpDir = Files.createTempDirectory(proofName);

        // hook for deleting tmpDir + content at program exit
        Runtime.getRuntime().addShutdownHook(new Thread(() -> {
            try {
                // delete the temporary directory with all contained files
                deleteDiskContent();
            } catch (IOException e) {
                // this is called at program exist, so we only print a console message
                LOGGER.info("Failed to delete tmp", e);
            }
        }));
    }

    ///////////////////////////////////////////////////////////////////////////////////////
    //////////////////// methods for loading files and opening streams ////////////////////
    ///////////////////////////////////////////////////////////////////////////////////////

    /**
     * Opens a stream for the resource addressed by the given URL, copying jar contents into the
     * repository on first access.
     * <p>
     * The jar file is registered in the copy map before its stored copy is dereferenced; the
     * dereference of the (nullable) copied path is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    public @Nullable InputStream getInputStream(URL url) throws IOException {
        String protocol = url.getProtocol();
        // currently, we support only two protocols: file and zip/jar
        if (protocol.equals("file")) {
            // url.getPath() may contain escaped characters -> we have to decode it
            // String path = URLDecoder.decode(url.getPath(), StandardCharsets.UTF_8.name());

            try {
                return copyAndOpenInputStream(Paths.get(url.toURI()));
            } catch (URISyntaxException e) {
                throw new IOException(e);
            }
        } else if (protocol.equals("jar")) {
            JarURLConnection juc = (JarURLConnection) url.openConnection();
            Path jarPath = Paths.get(juc.getJarFile().getName());

            if (isInternalResource(url)) {
                // do not copy anything, just establish the mapping
                map.put(jarPath, jarPath);
            } else {
                // copy the actual resource, but return an InputStream to the copy:
                // - copy resource from URL to repo
                // - add map entry URL -> file in repo
                // - return InputStream to copy
                // TODO: add private method registerPath or similar
                getInputStream(jarPath).close();
            }
            Path jarCopy = map.get(jarPath);

            // we have to create the URL as string:
            String entryStr = "jar:file:///" + jarCopy.toString() + "!/" + juc.getEntryName();
            // the lenient URL constructor is kept: the jar: entry is built from a filesystem
            // path, which is not a valid URI on Windows (backslashes)
            @SuppressWarnings("deprecation")
            URL entryURL = new URL(entryStr);

            return entryURL.openStream();
        } else {
            LOGGER.debug("This type of URL is not supported by the FileRepo!"
                + " Resource will not be copied to FileRepo!");
            return url.openStream(); // fallback without a copy
        }
    }

    private @Nullable InputStream copyAndOpenInputStream(Path path) throws IOException {
        // this method assumes that the path exists and is a valid (w/o protocol part as in URL!)

        final Path norm = path.toAbsolutePath().normalize();

        // map lookup if the current path was already requested
        final Path p = map.get(norm);
        if (p != null) {
            return new FileInputStream(p.toFile());
        }

        // internal files are not copied to repo (but added to map for faster lookup)
        if (isInternalFile(norm)) {
            // generate map entry
            map.put(norm, norm);

            // directly return an InputStream to the file
            return new FileInputStream(norm.toFile());
        }

        if (JAVA_MATCHER.matches(norm)) { // .java
            // copy to src/classpath/bootclasspath (depending on path)
            return getJavaFileInputStream(norm);
        } else if (KEY_MATCHER.matches(norm)) { // .key/.proof
            // copy to top level
            // adapt file references
            return getKeyFileInputStream(norm);
        } else if (ZIP_MATCHER.matches(norm)) { // .zip/.jar
            // extract to classpath folder (new folder with archive name)
            return getZipFileInputStream(norm);
        } else if (CLASS_MATCHER.matches(norm)) { // .class
            // copy to classpath
            return getClassFileInputStream(norm);
        }

        // Some code relies on this method returning null, not an exception
        return null;
    }

    private @Nullable InputStream getJavaFileInputStream(Path javaFile) throws IOException {
        // assumes that javaFile is an actual *.java file, path has to be absolute and normalized

        // read the (nullable) repo paths once and reuse the locals, so that the null checks
        // refine exactly the values passed to resolveAndCopy below (the checker does not refine
        // across two separate getter calls)
        final Path javaPath = getJavaPath();
        final Path bootclasspath = getBootclasspath();

        Path newFile = null;

        // Where is the file located (src, classpath, bootclasspath)?
        if (javaPath != null && javaFile.startsWith(javaPath)) { // src
            newFile = resolveAndCopy(javaFile, javaPath, Paths.get("src"));
        } else if (bootclasspath != null && javaFile.startsWith(bootclasspath)) { // bootclasspath
            newFile = resolveAndCopy(javaFile, bootclasspath, Paths.get("bootclasspath"));
        } else {
            var cpList = getClasspath();
            if (cpList != null) { // classpath
                // search for matching classpath in the list
                for (Path cp : cpList) {
                    if (javaFile.startsWith(cp)) { // only consider directories in classpath
                        // cp is a directory on javaFile's path, so it always has a parent
                        // -> we put the file into the corresponding subdir in our classpath folder
                        Path parent = Objects.requireNonNull(cp.getParent());

                        // we found the file location, so copy it
                        newFile = resolveAndCopy(javaFile, parent, Paths.get("classpath"));
                        break;
                    }
                }
            }
        }

        if (newFile != null) {
            return new FileInputStream(newFile.toFile());
        }

        return null;
    }

    /**
     * Opens a stream on the copy of the given key file inside the temporary directory of the
     * repository.
     * <p>
     * The temporary directory is always set before any repository stream is opened; the
     * dereference of the (nullable) temporary directory is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    private InputStream getKeyFileInputStream(Path keyFile) throws IOException {
        // compute the absolute target path (top level in repo);
        // a *.key/*.proof file always has a file name (a root path does not match the matcher)
        Path absTarget =
            tmpDir.resolve(Objects.requireNonNull(keyFile.getFileName()));

        // copy the key file to target path
        // IMPORTANT: Do not call adaptFileRefs here. This should be done when saving a repo.
        createDirsAndCopy(keyFile, absTarget);

        // register in map and list (for lookup and saving)
        map.put(keyFile, absTarget);
        addFile(keyFile);

        // return a FileInputStream to the copied file
        return new FileInputStream(absTarget.toFile());
    }

    private InputStream getZipFileInputStream(Path zipFile) throws IOException {
        // copy to classpath folder (zip/jar may only occur in classpath)
        // an archive file always has a parent directory (a root path does not match the matcher)
        Path newFile = resolveAndCopy(zipFile, Objects.requireNonNull(zipFile.getParent()),
            Paths.get("classpath"));
        // TODO: do we really want a FileInputStream here?
        return new FileInputStream(newFile.toFile());
    }

    private @Nullable InputStream getClassFileInputStream(Path classFile) throws IOException {
        // copy to classpath folder (*.class files may only occur in classpath)

        Path newFile = null;

        // class file may be in subdirectories
        // search for matching classpath in the list
        var cpList = getClasspath();
        if (cpList != null) {
            for (Path cp : cpList) {
                if (classFile.startsWith(cp)) { // only consider directories in classpath
                    // cp is a directory on classFile's path, so it always has a parent
                    // -> we put the file into the corresponding subdir in our classpath folder
                    Path parent = Objects.requireNonNull(cp.getParent());

                    // we found the file location, so copy it
                    newFile = resolveAndCopy(classFile, parent, Paths.get("classpath"));
                    break;
                }
            }
        }

        if (newFile != null) {
            // newFile = resolveAndCopy(classFile, classFile.getParent(), Paths.get("classpath"));
            return new FileInputStream(newFile.toFile());
        }
        return null;
    }

    // norm: absolute and normalized path of the requested file
    // containing: src, classpath, or bootclasspath folder containing norm (absolute and normalized)
    // target: src, classpath, or bootclasspath in repo (relative to repo base dir)
    /**
     * Copies the file at the given path into the repository and returns its absolute target path.
     * <p>
     * The temporary directory is always set before a file is copied into the repository; the
     * dereference of the (nullable) temporary directory is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    private Path resolveAndCopy(Path norm, Path containing, Path relTarget) throws IOException {
        // compute relative path from containing to norm
        Path rel = containing.relativize(norm);

        // compute the absolute target path of the file in repo
        Path absTarget = tmpDir.resolve(relTarget).resolve(rel);

        // copy the old file to target path
        createDirsAndCopy(norm, absTarget);

        // register in map and list (for lookup and saving)
        map.put(norm, absTarget);
        addFile(norm);

        // return the path of the copied file
        return absTarget;
    }


    /////////////////////////////////////////////////////////////////////////////////////
    //////////////////////////// methods for saving the repo ////////////////////////////
    /////////////////////////////////////////////////////////////////////////////////////

    /**
     * Creates a new file at the given repository-relative path inside the temporary directory.
     * <p>
     * The temporary directory is always set before a file is created; the dereference of the
     * (nullable) temporary directory is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    public OutputStream createOutputStream(Path path) throws FileNotFoundException {

        if (path.isAbsolute()) {
            // programming error!
            throw new IllegalArgumentException("The path is not relative: " + path);
        }

        // store the file inside the temporary directory (relative to tmp dir)
        Path absTarget = tmpDir.resolve(path);

        // store the path translation in map
        // -> do not do this, since there exists no copy of the file except in repo
        // Path translation = baseDir.resolve(path);
        // map.put(translation, absTarget);
        addFile(path);

        return new FileOutputStream(absTarget.toFile());
    }

    /**
     * Returns the repository-relative save name of the given path.
     * <p>
     * The temporary directory is always set before the save name is computed; the dereference of
     * the (nullable) temporary directory is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected Path getSaveName(Path path) {
        /*
         * assumption: a file with the given path has already been stored in the repo (via
         * getInputStream() or createOutputStream())
         */

        /*
         * the given path is: 1. absolute -> lookup translation in map, relativize to tmpDir 2.
         * relative to the base dir -> nothing to do
         */

        if (path.isAbsolute()) {
            // lookup translation in map, make relative to tmpDir;
            // by the method's assumption the file has already been stored, so the entry exists
            return tmpDir.relativize(Objects.requireNonNull(map.get(path.normalize())));
        } else {
            // already relative to tmpDir
            return path;
        }
    }

    /**
     * Opens a stream for the given repository path, interpreting it relative to the temporary
     * directory of the repository.
     * <p>
     * The temporary directory is always set before any repository stream is opened; the
     * dereference of the (nullable) temporary directory is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    protected @Nullable InputStream getInputStreamInternal(Path p) throws FileNotFoundException {
        Path concrete;
        if (p.isAbsolute()) { // p is absolute -> lookup in map
            concrete = map.get(p.normalize());
        } else { // p is relative -> interpret as relative to tmpDir
            concrete = tmpDir.resolve(p.normalize());
        }

        if (concrete == null) {
            return null;
        }

        // open new FileInputStream of the converted path
        return new FileInputStream(concrete.toFile());
    }

    /////////////////////////////////////////////////////////////////////////////////
    //////////////////////////// methods for cleaning up ////////////////////////////
    /////////////////////////////////////////////////////////////////////////////////

    /**
     * Releases all resources held by this repository.
     * <p>
     * The copy map is deliberately set to {@code null} although its field is non-null, so that all
     * referenced paths become garbage-collectable; a disposed repository is never used again, hence
     * the null assignment is safe and suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible" })
    protected void dispose() {
        if (isDisposed()) {
            return;
        }

        try {
            // delete the temporary directory with all contained files
            deleteDiskContent();
        } catch (IOException e) {
            LOGGER.info("Failed to delete disk content", e);
        }

        // set every held reference to null
        tmpDir = null;
        map = null;
        super.dispose();
    }

    /**
     * Deletes the temporary directory with all contents (if not already done).
     *
     * @throws IOException
     *         if the directory or one of its files is not accessible
     */
    private void deleteDiskContent() throws IOException {
        if (!isDisposed() && !GeneralSettings.keepFileRepos) {
            // tmpDir is set in the constructor and only cleared when the repo is disposed, so it is
            // non-null here (the checker cannot refine across the isDisposed() call)
            try (Stream<Path> s = Files.walk(Objects.requireNonNull(tmpDir))
                    .sorted(Comparator.reverseOrder())) {
                s.forEach(path -> {
                    try {
                        Files.deleteIfExists(path);
                        // path.delete();
                    } catch (IOException e) {
                        LOGGER.info("Could not clean up temp directory {}", path);
                    }
                });
            }
        }
    }
}
