/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.regex.Pattern;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Guards the JSpecify {@code @NullMarked} scope coverage of the main sources in {@code key.core}.
 * Every main source file must either live in a package whose {@code package-info.java} is marked
 * with {@code @NullMarked}, or declare {@code @NullMarked} itself.
 */
final class NullMarkedScopeTest {
    private static final Pattern NULL_MARKED = Pattern.compile("@NullMarked\\b");
    private static final Pattern TYPE_DECLARATION = Pattern.compile(
        "^\\s*(?:(?:public|protected|private|abstract|final|sealed|non-sealed|static)\\s+)*"
            + "(?:class|interface|enum|record|@interface)\\s+\\w+",
        Pattern.MULTILINE);

    @Test
    void everyMainClassIsNullMarked() throws IOException {
        final Path sourceRoot = Path.of("src", "main", "java");
        assertTrue(Files.isDirectory(sourceRoot), () -> "Main source root missing: " + sourceRoot);

        final Map<Path, Boolean> markedPackages = new HashMap<>();
        final List<Path> unmarked = new ArrayList<>();

        try (Stream<Path> paths = Files.walk(sourceRoot)) {
            final List<Path> javaFiles = paths
                    .filter(path -> fileName(path).endsWith(".java"))
                    .sorted()
                    .toList();

            for (Path file : javaFiles) {
                if (fileName(file).equals("package-info.java")) {
                    final Path packageDir = file.getParent();
                    if (packageDir != null && !markedPackages.containsKey(packageDir)) {
                        markedPackages.put(packageDir, hasNullMarked(file));
                    }
                }
            }

            for (Path file : javaFiles) {
                if (fileName(file).equals("package-info.java")) {
                    continue;
                }
                final Path packageDir = file.getParent();
                final boolean packageMarked =
                    packageDir != null && markedPackages.getOrDefault(packageDir, false);
                if (!packageMarked && !hasNullMarked(file)) {
                    unmarked.add(sourceRoot.relativize(file));
                }
            }
        }

        assertTrue(unmarked.isEmpty(), () -> "Unmarked classes: " + unmarked);
    }

    private static String fileName(Path file) {
        return Objects.requireNonNull(file.getFileName(), "path has no file name").toString();
    }

    private static boolean hasNullMarked(Path file) throws IOException {
        final String source = Files.readString(file, StandardCharsets.UTF_8);
        final String code = stripComments(source);
        if (NULL_MARKED.matcher(code).find()) {
            return true;
        }
        // Commented-out legacy stubs declare no type and therefore need no scope.
        return !TYPE_DECLARATION.matcher(code).find();
    }

    private static String stripComments(String source) {
        final StringBuilder result = new StringBuilder(source.length());
        boolean inLineComment = false;
        boolean inBlockComment = false;
        boolean inString = false;
        boolean inChar = false;
        for (int i = 0; i < source.length(); i++) {
            final char c = source.charAt(i);
            final char next = i + 1 < source.length() ? source.charAt(i + 1) : '\0';
            if (inLineComment) {
                if (c == '\n') {
                    inLineComment = false;
                    result.append(c);
                }
                continue;
            }
            if (inBlockComment) {
                if (c == '*' && next == '/') {
                    inBlockComment = false;
                    i++;
                }
                continue;
            }
            if (inString) {
                result.append(c);
                if (c == '\\') {
                    if (i + 1 < source.length()) {
                        result.append(next);
                        i++;
                    }
                } else if (c == '"') {
                    inString = false;
                }
                continue;
            }
            if (inChar) {
                result.append(c);
                if (c == '\\') {
                    if (i + 1 < source.length()) {
                        result.append(next);
                        i++;
                    }
                } else if (c == '\'') {
                    inChar = false;
                }
                continue;
            }
            if (c == '/' && next == '/') {
                inLineComment = true;
                i++;
            } else if (c == '/' && next == '*') {
                inBlockComment = true;
                i++;
            } else if (c == '"') {
                inString = true;
                result.append(c);
            } else if (c == '\'') {
                inChar = true;
                result.append(c);
            } else {
                result.append(c);
            }
        }
        return result.toString();
    }
}
