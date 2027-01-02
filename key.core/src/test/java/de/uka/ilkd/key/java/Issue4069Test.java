/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Path;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.speclang.Contract;

import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Regression tests for issue #4069: record constructors must not receive generated contracts that
 * ignore user-written constructor code or specifications.
 */
class Issue4069Test {

    private static final Path RESOURCES = Objects
            .requireNonNull(FindResources.getTestResourcesDirectory(), "test resources")
            .resolve("testcase/issues/4069");

    private static KeYEnvironment<?> load(String directory) {
        try {
            return KeYEnvironment.load(RESOURCES.resolve(directory), null, null, null);
        } catch (Exception e) {
            throw new RuntimeException(e);
        }
    }

    private static List<Contract> constructorContracts(KeYEnvironment<?> env, String className) {
        return targetContracts(env, className + "::" + className);
    }

    private static List<Contract> targetContracts(KeYEnvironment<?> env, String targetName) {
        return env.getSpecificationRepository().getAllContracts().stream()
                .filter(it -> it.getTarget().name().toString().equals(targetName))
                .toList();
    }

    private static List<Contract> methodContracts(KeYEnvironment<?> env, String methodName) {
        return env.getSpecificationRepository().getAllContracts().stream()
                .filter(it -> it.getTarget().name().toString().contains(methodName))
                .toList();
    }

    private static boolean proves(KeYEnvironment<?> env, Contract contract) throws Exception {
        Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
        Objects.requireNonNull(env.getProofControl(), "proof control")
                .startAndWaitForAutoMode(proof);
        return proof.closed();
    }

    @Test
    void generatedCompactConstructorContractAllowsExceptions() throws Exception {
        try (KeYEnvironment<?> env = load("compact-validation")) {
            List<Contract> constructors = constructorContracts(env, "Positive");
            assertEquals(1, constructors.size(),
                "a compact constructor without user specification gets exactly one contract");
            assertTrue(proves(env, constructors.get(0)),
                "the generated contract must allow the validating compact constructor to throw");
        }
    }

    @Test
    void falseClientContractIsNotClosed() throws Exception {
        try (KeYEnvironment<?> env = load("compact-validation")) {
            List<Contract> contracts = methodContracts(env, "makeNegative");
            assertEquals(1, contracts.size());
            assertFalse(proves(env, contracts.get(0)),
                "new Positive(-1) throws, so \\result == -1 must not be provable");
        }
    }

    @Test
    void userSpecificationOnCompactConstructorIsPreserved() throws Exception {
        try (KeYEnvironment<?> env = load("compact-specified")) {
            List<Contract> constructors = constructorContracts(env, "Specified");
            assertEquals(2, constructors.size(),
                "the two user specification cases must be preserved, without a generated one");
            for (Contract contract : constructors) {
                assertTrue(proves(env, contract),
                    "user specification must be provable: " + contract);
            }
        }
    }

    @Test
    void clientProvesWithUserSpecification() throws Exception {
        try (KeYEnvironment<?> env = load("compact-specified")) {
            List<Contract> contracts = methodContracts(env, "make");
            assertEquals(1, contracts.size());
            assertTrue(proves(env, contracts.get(0)),
                "with a user specification the valid client contract must be provable");
        }
    }

    @Test
    void explicitConstructorIsNotDuplicated() {
        try (KeYEnvironment<?> env = load("explicit-constructor")) {
            assertEquals(2, constructorContracts(env, "Explicit").size(),
                "an explicit canonical constructor must keep exactly its two user cases");
        }
    }

    @Test
    void explicitConstructorWithOtherSpellingOfTheTypeIsNotDuplicated() {
        // R(P p) is the canonical constructor of record R(Outer.P p) (JLS 8.10.4.1).
        try (KeYEnvironment<?> env = load("explicit-spelling")) {
            assertEquals(2, targetContracts(env, "Outer.R::R").size(),
                "the canonical constructor must keep exactly its two user cases");
        }
    }

    @ParameterizedTest
    @ValueSource(strings = { "wrong", "parenthesizedWrong" })
    void compactConstructorAssigningAParameterGetsNoFalseContract(String method) throws Exception {
        // The field gets the final value of the parameter (JLS 8.10.4.2): new Abs(-5).value() is 5.
        try (KeYEnvironment<?> env = load("compact-normalizing")) {
            List<Contract> contracts = methodContracts(env, method);
            assertEquals(1, contracts.size());
            assertFalse(proves(env, contracts.get(0)),
                "the value of the record is 5, so \\result == -5 must not be provable");
        }
    }

    @Test
    void recordWithReferenceComponentLoads() throws Exception {
        try (KeYEnvironment<?> env = load("reference-component")) {
            List<Contract> constructors = constructorContracts(env, "Named");
            assertEquals(1, constructors.size());
            assertTrue(proves(env, constructors.get(0)));
        }
    }

    @Test
    void recordWithoutComponentsLoads() throws Exception {
        try (KeYEnvironment<?> env = load("no-components")) {
            List<Contract> constructors = constructorContracts(env, "Empty");
            assertEquals(1, constructors.size());
            assertTrue(proves(env, constructors.get(0)));
        }
    }
}
