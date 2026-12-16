/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.Field;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests that {@code .jml} files are overlays on a Java declaration (issue #779): Java members are
 * kept and the JML is merged in. More than one JML file for the same class is rejected.
 */
class Issue779JmlOverlayTest {

    @Test
    void jmlOverlayKeepsJavaMembersAndAddsJmlSpecs() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-overlay"), null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getKeYJavaType("b.B");
            assertNotNull(type, "class b.B must be loaded");
            TypeDeclaration declaration = (TypeDeclaration) type.getJavaType();
            assertNotNull(declaration, "class b.B must have a Java declaration");

            List<String> fields = fieldNames(env, declaration);
            assertTrue(fields.stream().anyMatch(it -> it.endsWith("::x")),
                "the Java field x must be kept, but got " + fields);
            assertTrue(fields.stream().anyMatch(it -> it.endsWith("::jmlField")),
                "the model field from B.jml must be merged in, but got " + fields);

            List<String> contracts = contractTexts(env, "getX");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("42")),
                "the JML contract from B.jml must be merged in, but got " + contracts);
        }
    }

    @Test
    void jmlFileReplacesSpecificationsOfJavaFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-replaces-java"), null, null, null)) {
            List<String> contracts = contractTexts(env, "K::get");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("= 2")),
                "the JML contract (result == 2) must be used, but got " + contracts);
            assertFalse(contracts.stream().anyMatch(it -> it.contains("= 1")),
                "the Java file's contract (result == 1) must be ignored, but got " + contracts);
        }
    }

    @Test
    void jmlParameterRenameDoesNotShadowField() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-field"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.R"), "class pk.R must be loaded");
        }
    }

    @Test
    void jmlParameterRenameDoesNotClashWithLocalVariable() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-local"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.L"), "class pk.L must be loaded");
        }
    }

    @Test
    void jmlStatementInConstructorBodyKeepsParameterName() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-stmt"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.Q"), "class pk.Q must be loaded");
            List<String> contracts = contractTexts(env, "pk.Q");
            assertTrue(contracts.stream()
                    .anyMatch(it -> it.contains("x >= 0") && it.contains("self.x = x")),
                "the Q.jml parameter v must be renamed to the Java parameter x, but got "
                    + contracts);
        }
    }

    @Test
    void pureModifierInJavaAndJmlFileLoadsWithoutDuplicate() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-pure-both"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.U"), "class pk.U must be loaded");
        }
    }

    @Test
    void jmlMethodWithoutJavaCounterpartFailsTheLoad() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-unknown-method"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("no matching Java declaration"),
            "expected missing Java counterpart error, but got " + messages);
        assertTrue(messages.contains("m(long)"),
            "expected the offending signature in the error, but got " + messages);
    }

    @Test
    void jmlModifierMismatchFailsTheLoad() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-modifier-mismatch"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("different Java modifiers"),
            "expected modifier mismatch error, but got " + messages);
        assertTrue(messages.contains("STATIC"),
            "expected the differing modifier in the error, but got " + messages);
    }

    @Test
    void multipleJmlFilesForOneClassAreRejected() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-last"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("more than one JML specification file"),
            "expected duplicate JML file error, but got " + messages);
        assertTrue(messages.contains("C.jml") && messages.contains("C2.jml"),
            "expected both JML files in the error, but got " + messages);
    }

    private static Path problem(String folder) throws Exception {
        return Path.of(Issue779JmlOverlayTest.class
                .getResource("/testcase/issues/779/" + folder + "/problem.key").toURI());
    }

    private static String messageChain(Throwable throwable) {
        StringBuilder messages = new StringBuilder();
        for (Throwable current = throwable; current != null; current = current.getCause()) {
            messages.append(current.getMessage()).append('\n');
        }
        return messages.toString();
    }

    private static List<String> fieldNames(KeYEnvironment<?> env, TypeDeclaration declaration) {
        List<String> fields = new ArrayList<>();
        for (Field field : env.getJavaInfo().getAllFields(declaration)) {
            fields.add(field.getName());
        }
        return fields;
    }

    private static List<String> contractTexts(KeYEnvironment<?> env, String methodName) {
        List<String> contracts = new ArrayList<>();
        for (Contract contract : env.getSpecificationRepository().getAllContracts()) {
            if (contract.getName().contains(methodName)) {
                contracts.add(contract.getPlainText(env.getServices()));
            }
        }
        return contracts;
    }
}
