/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.util.java;

import java.io.File;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

import org.jspecify.annotations.Nullable;

/**
 * Resolves the Java launcher to start a child JVM with.
 */
public final class JavaLauncher {

    private JavaLauncher() {
        /* This utility class should not be instantiated */
    }

    /**
     * Returns the Java launcher to start a child JVM with.
     * <p>
     * The launcher of the JVM running this process is preferred, so that a child process runs on
     * the same JDK as the classes it loads. Otherwise, a class file compiled for a newer Java
     * release fails with an {@link UnsupportedClassVersionError} on an older {@code java} found on
     * the {@code PATH}. If the launcher of the current JVM is not available, the directories of
     * the {@code PATH} environment variable are searched in order. If no launcher is found there
     * either, the plain name {@code java} is returned and the operating system resolves it, which
     * reports a missing launcher as a process start failure.
     *
     * @return the path to a Java launcher, or {@code java} if no launcher could be located
     */
    public static String javaExecutable() {
        String javaHome = System.getProperty("java.home");
        if (javaHome != null && !javaHome.isBlank()) {
            Path launcher = Paths.get(javaHome, "bin", executableName());
            if (Files.isExecutable(launcher)) {
                return launcher.toAbsolutePath().toString();
            }
        }

        Path onPath = findOnPath();
        return onPath != null ? onPath.toString() : executableName();
    }

    private static @Nullable Path findOnPath() {
        String path = System.getenv("PATH");
        if (path == null || path.isBlank()) {
            return null;
        }
        String executable = executableName();
        for (String entry : path.split(File.pathSeparator)) {
            String directory = stripQuotes(entry.strip());
            if (directory.isEmpty()) {
                continue;
            }
            Path candidate = Paths.get(directory, executable);
            if (Files.isExecutable(candidate)) {
                return candidate.toAbsolutePath();
            }
        }
        return null;
    }

    private static String executableName() {
        return System.getProperty("os.name", "").startsWith("Windows") ? "java.exe" : "java";
    }

    /**
     * Windows {@code PATH} entries may be surrounded by quotes if they contain spaces.
     */
    private static String stripQuotes(String entry) {
        if (entry.length() >= 2 && entry.startsWith("\"") && entry.endsWith("\"")) {
            return entry.substring(1, entry.length() - 1);
        }
        return entry;
    }
}
