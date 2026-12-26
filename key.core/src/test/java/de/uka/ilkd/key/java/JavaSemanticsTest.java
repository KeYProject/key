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
 * Proves the problems in {@code testcase/javaSemantics}. Each subfolder holds the problems of one
 * topic and the sources they load.
 */
public class JavaSemanticsTest extends ProblemFolderTest {

    public JavaSemanticsTest() throws IOException {
        super("/testcase/javaSemantics");
    }

    /** Array initializers in local variables, fields and nested arrays. */
    @TestFactory
    Stream<DynamicTest> arrayInitializers() throws Exception {
        return problems("arrayInitializers");
    }

    /** Array creation expressions whose trailing dimensions have no size (JLS 15.10). */
    @TestFactory
    Stream<DynamicTest> arrayCreation() throws Exception {
        return problems("arrayCreation");
    }

    /** The implicit method {@code equals} of a record with array components (JLS 8.10.3). */
    @TestFactory
    Stream<DynamicTest> arrayComponents() throws Exception {
        return problems("arrayComponents");
    }

    /** Values of constant variables, including escapes and constants of interfaces. */
    @TestFactory
    Stream<DynamicTest> constants() throws Exception {
        return problems("constants");
    }

    /** Reads and writes of fields inherited from a superclass or an interface. */
    @TestFactory
    Stream<DynamicTest> inheritedFields() throws Exception {
        return problems("inheritedFields");
    }

    /** Static field initializers and the order of class initialization. */
    @TestFactory
    Stream<DynamicTest> staticInitialisation() throws Exception {
        return problems("staticInitialisation");
    }

    /** Contracts and method bodies used in a method frame whose {@code this} is null. */
    @TestFactory
    Stream<DynamicTest> methodFrame() throws Exception {
        return problems("methodFrame");
    }

    /** Ghost fields are initialized like Java fields, in textual order (JML RM 3.5). */
    @TestFactory
    Stream<DynamicTest> ghostInitializers() throws Exception {
        return problems("ghostInitializers");
    }

    /** The constructor that a class instance creation expression calls is accessible (JLS 6.6). */
    @TestFactory
    Stream<DynamicTest> constructorAccess() throws Exception {
        return problems("constructorAccess");
    }

    /** Switch statements with a selector expression of type String (JLS 14.11.1.2, 14.11.3). */
    @TestFactory
    Stream<DynamicTest> switchString() throws Exception {
        return problems("switchString");
    }

    /** The assignable clause of a loop is evaluated in the state before the loop. */
    @TestFactory
    Stream<DynamicTest> loopInvariants() throws Exception {
        return problems("loopInvariants");
    }

    /** Local variables that a loop or block with a specification modifies. */
    @TestFactory
    Stream<DynamicTest> modifiedLocalVariables() throws Exception {
        return problems("modifiedLocalVariables");
    }

    /** Evaluation of the receiver when creating a bound method reference. */
    @TestFactory
    Stream<DynamicTest> methodReferences() throws Exception {
        return problems("methodReferences");
    }
}
