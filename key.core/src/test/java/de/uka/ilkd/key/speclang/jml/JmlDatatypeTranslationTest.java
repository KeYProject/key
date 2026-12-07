/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Locks the end-to-end path of a JML {@code \datatype} declaration whose constructor is used in a
 * {@code \match} inside a contract: the declaration is registered in the initial configuration and
 * the proof obligation is constructible (JMLTK_GAPS §28).
 */
class JmlDatatypeTranslationTest {

    @Test
    void datatypeTypesBridgeProgramDeclarationsAndQuantifierBinders() throws Exception {
        Path javaFile = HelperClassForTests.TESTCASE_DIRECTORY
                .resolve("jmltkfeatures/datatypebridge/DatatypeBridge.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            var services = env.getServices();
            var nat = services.getJavaInfo().getKeYJavaType("Nat");
            assertNotNull(nat, "the datatype must be usable as a type");
            assertEquals("Nat", nat.getSort().name().toString(),
                "the datatype type must be backed by the datatype sort");
            var counter = services.getJavaInfo().getAttribute("counter",
                services.getJavaInfo().getKeYJavaType("DatatypeBridge"));
            assertNotNull(counter, "the ghost declaration of datatype type must be converted");
            assertEquals(nat.getSort(), counter.getKeYJavaType().getSort(),
                "the ghost variable must have the datatype sort");
            assertTrue(env.getInitConfig().getTaclets().stream()
                    .anyMatch(t -> t.name().toString().equals("Nat_len_1")),
                "the datatype equation must be registered as an axiom taclet");
            assertFalse(env.getProofContracts().isEmpty(), "expected the datatype contracts");
            for (var contract : env.getProofContracts()) {
                assertNotNull(env.createProof(contract.createProofObl(env.getInitConfig())),
                    "the proof obligation of " + contract.getName() + " must be constructible");
            }
        } finally {
            env.dispose();
        }
    }

    @Test
    void parametricDatatypeIsMonomorphisedAndUsableInBinders() throws Exception {
        Path javaFile = HelperClassForTests.TESTCASE_DIRECTORY
                .resolve("jmltkfeatures/datatypeparametric/ParametricList.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            var services = env.getServices();
            var list = services.getJavaInfo().getKeYJavaType("List");
            assertNotNull(list, "the monomorphised datatype must be usable as a type");
            assertEquals("List", list.getSort().name().toString(),
                "the datatype type must be backed by the monomorphised datatype sort");
            assertTrue(env.getInitConfig().getTaclets().stream()
                    .anyMatch(t -> t.name().toString().equals("List_plen_0")),
                "the parametric function body must become an axiom taclet");
            assertFalse(env.getProofContracts().isEmpty(), "expected the datatype contracts");
            for (var contract : env.getProofContracts()) {
                assertNotNull(env.createProof(contract.createProofObl(env.getInitConfig())),
                    "the proof obligation of " + contract.getName() + " must be constructible");
            }
        } finally {
            env.dispose();
        }
    }

    @Test
    void datatypeDeclarationIsRegisteredAndMatchTranslates() throws Exception {
        Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY
                    .resolve("jmltkfeatures/datatype/DatatypeMatch.java");

        KeYEnvironment<?> env = KeYEnvironment.load(javaFile);
        try {
            var contracts = env.getProofContracts();
            assertFalse(contracts.isEmpty(), "expected the datatype contract");
            var contract = contracts.getFirst();
            assertNotNull(env.createProof(contract.createProofObl(env.getInitConfig())),
                "the proof obligation of " + contract.getName() + " must be constructible");
            assertNotNull(env.getServices().getNamespaces().functions().lookup(
                new org.key_project.logic.Name("succ")),
                "the datatype constructor succ must be registered as a logic function");
        } finally {
            env.dispose();
        }
    }
}
