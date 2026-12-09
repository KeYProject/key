/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.IOException;
import java.util.stream.Stream;

import org.junit.jupiter.api.Disabled;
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

    /** The declaration that a simple name of a field, method or type denotes. */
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

    /** Contracts and method bodies used on an enclosing instance that is null. */
    @TestFactory
    Stream<DynamicTest> enclosingInstance() throws Exception {
        return problems("enclosingInstance");
    }

    /**
     * Names in nested classes that JMLtk 1.0.1 resolves to the wrong declaration: hidden and
     * not inherited fields, private and not inherited overloads, static methods of the
     * enclosing class.
     */
    @Disabled("needs the JMLtk fixes of jmltk#124 and jmltk#125")
    @TestFactory
    Stream<DynamicTest> jmltk() throws Exception {
        return problems("jmltk");
    }

    /**
     * Qualified {@code C.this} of a class that is not the immediately enclosing one, in code and
     * in specifications, which JMLtk 1.0.1 does not resolve to {@code C}.
     */
    @Disabled("needs the JMLtk fixes of jmltk#124 and jmltk#125")
    @TestFactory
    Stream<DynamicTest> jmltkQualifiedThis() throws Exception {
        return problems("jmltkQualifiedThis");
    }
}
