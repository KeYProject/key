/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;

import de.uka.ilkd.key.proof.Proof;

import org.jspecify.annotations.Nullable;

/**
 * Bounded and sandboxed access to the files of the current Java model. Used by the built-in file
 * tools, by the {@code @file:...} prompt references and by the file listing UI.
 * <p>
 * All operations are confined to the model directory of the current proof (the {@code jail}). For
 * proofs without a Java model, the directory of the initial source file is used, and finally the
 * working directory, so that file references and shell commands remain usable. Absolute paths
 * outside the jail, {@code ..} segments and symlink escapes are rejected.
 *
 * @author Alexander Weigl
 */
public final class FileAccess {
    /** Directories skipped while enumerating the model tree. */
    private static final List<String> SKIP_DIRS = List.of(".git", ".hg", ".svn", "build",
        "target", "out", "node_modules", ".gradle", ".idea", ".classpath");

    /** Extensions treated as binary and listed but not offered for reading. */
    private static final List<String> BINARY_EXTENSIONS =
        List.of(".class", ".jar", ".jpg", ".jpeg", ".png", ".gif", ".webp", ".pdf", ".zip",
            ".gz", ".bin", ".o", ".so", ".dll");

    private FileAccess() {
    }

    /** Returns the model directory of the given proof, or {@code null} if unavailable. */
    public static @Nullable Path modelRoot(@Nullable Proof proof) {
        if (proof == null) {
            return null;
        }
        var javaModel = proof.getEnv().getServicesForEnvironment().getJavaModel();
        if (javaModel == null) {
            return null;
        }
        var dir = javaModel.getModelDir();
        if (dir != null) {
            return dir;
        }
        // proofs without a model directory (e.g. .key problems): the directory of the initial
        // source file is the next best jail
        var initial = javaModel.getInitialFile();
        if (initial != null) {
            return initial.toAbsolutePath().getParent();
        }
        // otherwise the working directory: file references and shell commands remain usable
        return Path.of("").toAbsolutePath();
    }

    /**
     * Lists regular files under the model directory, bounded to
     * {@link LlmSettings#getMaxModelListingEntries()} entries. Never returns {@code null}.
     */
    public static List<Path> listFiles(@Nullable Proof proof) {
        return listFiles(proof, LlmSettings.INSTANCE.getMaxModelListingEntries());
    }

    /** Lists regular files, bounded to {@code limit} entries. */
    public static List<Path> listFiles(@Nullable Proof proof, int limit) {
        var root = modelRoot(proof);
        if (root == null) {
            return List.of();
        }
        if (!Files.exists(root)) {
            return List.of();
        }
        try {
            if (Files.isRegularFile(root)) {
                return List.of(root);
            }
            var result = new ArrayList<Path>();
            try (var stream = Files.walk(root)) {
                stream.limit(2L * limit).forEach(p -> {
                    if (result.size() < limit && Files.isRegularFile(p)
                            && !inSkippedDirectory(p)) {
                        result.add(p);
                    }
                });
            }
            result.sort(Comparator.comparing(p -> relative(root, p)));
            return result;
        } catch (IOException e) {
            return List.of();
        }
    }

    /** Whether any path segment of {@code p} (relative to its root) is a skipped directory. */
    private static boolean inSkippedDirectory(Path p) {
        for (Path part : p) {
            if (SKIP_DIRS.contains(part.toString())) {
                return true;
            }
        }
        return false;
    }

    private static String relative(Path root, Path p) {
        try {
            return root.relativize(p).toString();
        } catch (IllegalArgumentException e) {
            return p.toString();
        }
    }

    /**
     * Resolves a possibly relative path against the model jail. Returns {@code null} if the
     * resolved path escapes the jail (or the jail is unavailable), lexically or via symlinks.
     */
    public static @Nullable Path resolveInModel(@Nullable Proof proof, String requested) {
        var root = modelRoot(proof);
        if (root == null) {
            return null;
        }
        return resolveInRoot(root, requested);
    }

    /**
     * Resolves {@code requested} against the given jail root and verifies containment on the
     * resolved real path: {@code ..} segments, absolute paths outside the root and symlinks
     * pointing outside the root (including dangling symlinks and symlinked parent directories of
     * files that do not exist yet) are rejected. Returns {@code null} when the path escapes.
     */
    static @Nullable Path resolveInRoot(Path root, String requested) {
        Path rootAbs = root.toAbsolutePath().normalize();
        Path rootReal;
        try {
            rootReal = rootAbs.toRealPath();
        } catch (IOException e) {
            // jail does not exist yet: fall back to the lexical root
            rootReal = rootAbs;
        }
        Path req;
        try {
            req = Path.of(requested);
        } catch (java.nio.file.InvalidPathException e) {
            return null;
        }
        Path resolved = req.isAbsolute() ? req.normalize() : rootAbs.resolve(req).normalize();
        if (!resolved.startsWith(rootAbs) && !resolved.startsWith(rootReal)) {
            return null;
        }
        Path real = realPathAllowingMissing(resolved);
        if (real == null || !real.startsWith(rootReal)) {
            return null;
        }
        return resolved;
    }

    /**
     * Resolves all symlinks of {@code path} even if the path (or some of its parents) does not
     * exist yet: the existing ancestor prefix is resolved via {@code toRealPath()} (which fails
     * for dangling symlinks, causing rejection) and the missing suffix is appended.
     */
    private static @Nullable Path realPathAllowingMissing(Path path) {
        Path existing = path;
        var missing = new ArrayDeque<Path>();
        while (existing != null
                && !Files.exists(existing, java.nio.file.LinkOption.NOFOLLOW_LINKS)) {
            missing.addFirst(existing.getFileName());
            existing = existing.getParent();
        }
        if (existing == null) {
            return null;
        }
        Path real;
        try {
            real = existing.toRealPath();
        } catch (IOException e) {
            // dangling symlink or unreadable prefix
            return null;
        }
        for (Path part : missing) {
            real = real.resolve(part);
        }
        return real.normalize();
    }

    /** Reads a text file, bounded to the settings' size and character caps. */
    public static String readText(Path path) throws IOException {
        var text = readTextComplete(path);
        int cap = Math.max(1, LlmSettings.INSTANCE.getMaxFileContentChars());
        if (text.length() > cap) {
            text = text.substring(0, cap) + "\n... [truncated]";
        }
        return text;
    }

    /**
     * Reads a text file bounded only by the size cap ({@link LlmSettings#getMaxFileSizeKB()},
     * no character cap). Used by the {@code read} and {@code grep} tools, which apply their own
     * line/size bounds; the prompt-embedding path ({@link #readText}) still caps characters.
     */
    public static String readTextComplete(Path path) throws IOException {
        if (!Files.isRegularFile(path)) {
            throw new IOException("not a regular file: " + path);
        }
        long maxBytes = LlmSettings.INSTANCE.getMaxFileSizeKB() * 1024L;
        if (Files.size(path) > maxBytes) {
            throw new IOException("file larger than maxFileSizeKB");
        }
        return Files.readString(path, StandardCharsets.UTF_8);
    }

    /** Whether a file is considered binary (by extension) and not offered for reading. */
    public static boolean isBinary(String fileName) {
        var lower = fileName.toLowerCase();
        for (String ext : BINARY_EXTENSIONS) {
            if (lower.endsWith(ext)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Returns the relative name of a file inside the model tree (or its absolute path if it is
     * outside), used for {@code @file:...} references.
     */
    public static @Nullable String relativeName(@Nullable Proof proof, Path absolute) {
        var root = modelRoot(proof);
        if (root == null) {
            return absolute.toString();
        }
        try {
            if (absolute.startsWith(root)) {
                // forward slashes: relative names are used as @references in prompts
                return root.relativize(absolute).toString().replace('\\', '/');
            }
        } catch (IllegalArgumentException e) {
            // fall through
        }
        return null;
    }

    /** Directories that are always skipped during enumeration. */
    public static List<String> skipDirectories() {
        return SKIP_DIRS;
    }
}
