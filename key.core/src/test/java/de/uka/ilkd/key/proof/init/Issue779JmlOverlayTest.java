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
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests that {@code .jml} files are overlays on a Java declaration (issue #779): Java members are
 * kept, JML is merged in, and the last JML file wins.
 */
class Issue779JmlOverlayTest {

    @Test
    void jmlOverlayKeepsJavaMembersAndAddsJmlSpecs() throws Exception {
        Path problem = Path.of(Issue779JmlOverlayTest.class
                .getResource("/testcase/issues/779/jml-overlay/problem.key").toURI());

        try (KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null)) {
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
    void lastJmlFileWins() throws Exception {
        Path problem = Path.of(Issue779JmlOverlayTest.class
                .getResource("/testcase/issues/779/jml-last/problem.key").toURI());

        try (KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getKeYJavaType("c.C");
            assertNotNull(type, "class c.C must be loaded");
            TypeDeclaration declaration = (TypeDeclaration) type.getJavaType();
            assertNotNull(declaration, "class c.C must have a Java declaration");

            List<String> contracts = contractTexts(env, "getC");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("22")),
                "the last JML file (C2.jml) must win, but got " + contracts);
            assertFalse(contracts.stream().anyMatch(it -> it.contains("11")),
                "the earlier JML file (C.jml) must be replaced, but got " + contracts);
        }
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
