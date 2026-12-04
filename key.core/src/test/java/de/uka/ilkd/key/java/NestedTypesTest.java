/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.IOException;
import java.util.stream.Stream;

import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

/**
 * Proves the problems on nested types in {@code testcase/nestedTypes}. Each subfolder holds the
 * problems of one topic and the sources they load.
 */
public class NestedTypesTest extends ProblemFolderTest {

    public NestedTypesTest() throws IOException {
        super("/testcase/nestedTypes");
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
}
