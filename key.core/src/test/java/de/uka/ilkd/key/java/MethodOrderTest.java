/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests that the methods of a class are listed in source code order and its subtypes by name.
 */
class MethodOrderTest {
    private static final String SOURCE = """
            class Base {
                void b3() {} void b1() {} void b2() {}
            }

            class Sub extends Base {
                void m5() {} void m3() {} void m1() {} void m6() {} void m4() {} void m2() {}
            }

            class C extends Base {}
            class A extends Base {}
            class D extends Base {}
            class B extends Base {}
            """;

    @Test
    void orderIsDeterministic(@TempDir Path dir) throws Exception {
        final Path file = dir.resolve("Base.java");
        Files.writeString(file, SOURCE);
        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            final JavaInfo javaInfo = env.getJavaInfo();
            final List<String> methods = javaInfo
                    .getAllProgramMethods(
                        Objects.requireNonNull(javaInfo.getKeYJavaType("Sub"), "type Sub"))
                    .stream()
                    .map(IProgramMethod::getName).filter(name -> name.matches("[bm][0-9]"))
                    .toList();
            assertEquals(List.of("m5", "m3", "m1", "m6", "m4", "m2", "b3", "b1", "b2"), methods);
            final List<String> subtypes = javaInfo
                    .getAllSubtypes(
                        Objects.requireNonNull(javaInfo.getKeYJavaType("Base"), "type Base"))
                    .stream().map(type -> type.getFullName()).toList();
            assertEquals(List.of("A", "B", "C", "D", "Sub"), subtypes);
        }
    }
}
