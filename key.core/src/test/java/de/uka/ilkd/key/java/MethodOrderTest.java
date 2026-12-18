/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.IProgramMethod;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests that {@link JavaInfo} returns the methods of a class in source code order.
 */
class MethodOrderTest {
    private static final String SOURCE = """
            class Base {
                void base3() {}
                void base1() {}
                void base2() {}
            }

            class Methods extends Base {
                void m07() {}
                void m03() {}
                void m11() {}
                void m01() {}
                void m09() {}
                void m05() {}
                void m12() {}
                void m02() {}
                void m10() {}
                void m04() {}
                void m08() {}
                void m06() {}
            }
            """;

    private static final List<String> METHODS = List.of("m07", "m03", "m11", "m01", "m09", "m05",
        "m12", "m02", "m10", "m04", "m08", "m06");

    private static final List<String> BASE_METHODS = List.of("base3", "base1", "base2");

    @Test
    void locallyDeclaredMethodsAreInSourceCodeOrder(@TempDir Path dir) throws Exception {
        try (KeYEnvironment<?> env = load(dir)) {
            final JavaInfo javaInfo = env.getJavaInfo();
            final KeYJavaType type = javaInfo.getKeYJavaType("Methods");
            assertEquals(METHODS,
                names(javaInfo.getAllProgramMethodsLocallyDeclared(type), Set.of("Methods")));
        }
    }

    @Test
    void allMethodsAreInSourceCodeOrder(@TempDir Path dir) throws Exception {
        try (KeYEnvironment<?> env = load(dir)) {
            final JavaInfo javaInfo = env.getJavaInfo();
            final KeYJavaType type = javaInfo.getKeYJavaType("Methods");
            final List<String> expected = new ArrayList<>(METHODS);
            expected.addAll(BASE_METHODS);
            assertEquals(expected,
                names(javaInfo.getAllProgramMethods(type), Set.of("Methods", "Base")));
        }
    }

    private static KeYEnvironment<?> load(Path dir) throws Exception {
        final Path file = dir.resolve("Methods.java");
        Files.writeString(file, SOURCE);
        return KeYEnvironment.load(file);
    }

    /** Returns the names of the methods that are declared in source code of the given classes. */
    private static List<String> names(List<? extends IProgramMethod> methods,
            Set<String> classes) {
        return methods.stream()
                .filter(method -> !method.isImplicit()
                        && classes.contains(method.getContainerType().getFullName()))
                .map(IProgramMethod::getName)
                .toList();
    }
}
