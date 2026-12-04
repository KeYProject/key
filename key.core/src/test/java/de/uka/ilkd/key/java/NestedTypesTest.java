/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.IOException;
import java.net.URISyntaxException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.stream.Stream;

import de.uka.ilkd.key.proof.runallproofs.GenerateUnitTestsUtil;
import de.uka.ilkd.key.proof.runallproofs.ProveTest;

import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.Tag;
import org.junit.jupiter.api.TestFactory;

/**
 * Proves the problems on nested types in {@code testcase/nestedTypes}. Each subfolder holds the
 * problems of one topic and the sources they load. A problem whose file name ends in
 * {@code Wrong} is not provable. Every other problem is provable. The global settings and the
 * reload of closed proofs are those of the regression proofs.
 */
@Tag("slow")
@Tag("owntest")
public class NestedTypesTest extends ProveTest {

    public NestedTypesTest() throws IOException {
        globalSettings = GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties");
        reloadEnabled = true;
        statisticsFile = "";
    }

    /** Instance creation, constructors and their order. */
    @TestFactory
    Stream<DynamicTest> creation() throws Exception {
        return problems("creation");
    }

    /** Inner classes as superclasses and the enclosing instance of the superclass part. */
    @TestFactory
    Stream<DynamicTest> superclass() throws Exception {
        return problems("superclass");
    }

    /** The declaration that a simple name of a field or method denotes. */
    @TestFactory
    Stream<DynamicTest> nameResolution() throws Exception {
        return problems("nameResolution");
    }

    /** Accesses through a qualified {@code C.this}. */
    @TestFactory
    Stream<DynamicTest> qualifiedThis() throws Exception {
        return problems("qualifiedThis");
    }

    /** Dynamic dispatch and {@code T.super.m()}. */
    @TestFactory
    Stream<DynamicTest> dispatch() throws Exception {
        return problems("dispatch");
    }

    /** Implicitly static member types and member types of records, enums and interfaces. */
    @TestFactory
    Stream<DynamicTest> kinds() throws Exception {
        return problems("kinds");
    }

    private Stream<DynamicTest> problems(String folder) throws IOException, URISyntaxException {
        Path dir = Path.of(Objects.requireNonNull(
            NestedTypesTest.class.getResource("/testcase/nestedTypes/" + folder)).toURI());
        List<Path> files;
        try (Stream<Path> list = Files.list(dir)) {
            files = list.filter(p -> p.getFileName().toString().endsWith(".key")).sorted()
                    .toList();
        }
        return files.stream().map(file -> {
            String name = file.getFileName().toString();
            boolean provable = !name.endsWith("Wrong.key");
            return DynamicTest.dynamicTest(name, () -> {
                if (provable) {
                    assertProvability(file.toString());
                } else {
                    assertUnProvability(file.toString());
                }
            });
        });
    }
}
