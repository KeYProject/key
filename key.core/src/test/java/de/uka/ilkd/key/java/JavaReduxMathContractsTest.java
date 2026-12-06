/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.HelperClassForTests;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Exercises the JavaRedux contracts for the integer arithmetic methods added for
 * <a href="https://github.com/KeYProject/key/issues/4073">KeY issue 4073</a>:
 * {@code Math.*Exact}, {@code Math.floorDiv}/{@code floorMod} and {@code Long.compare}/{@code
 * Long.signum}.
 *
 * <p>
 * Every contract of {@code MathExactClient} is proved. Its methods only call the corresponding
 * JavaRedux method, so a proof closes only if the method is declared and its contract is
 * applicable for the caller's preconditions.
 */
class JavaReduxMathContractsTest {

    private static final Path TEST_DIRECTORY =
        HelperClassForTests.TESTCASE_DIRECTORY.resolve("java4073");

    private static KeYEnvironment<DefaultUserInterfaceControl> environment;
    private static InitConfig initConfig;
    private static JavaInfo javaInfo;

    @BeforeAll
    static void setUp() throws ProblemLoaderException {
        environment = KeYEnvironment.load(TEST_DIRECTORY.resolve("testFile.key"));
        initConfig = environment.getInitConfig();
        javaInfo = environment.getJavaInfo();
    }

    @AfterAll
    static void tearDown() {
        if (environment != null) {
            environment.dispose();
        }
    }

    @Test
    void resolvesExactAndFloorMethods() {
        KeYJavaType math = javaInfo.getKeYJavaType("java.lang.Math");
        KeYJavaType longType = javaInfo.getKeYJavaType("long");
        KeYJavaType intType = javaInfo.getKeYJavaType("int");
        KeYJavaType client = javaInfo.getKeYJavaType("MathExactClient");

        assertReturnType(math, "multiplyExact", List.of(longType, longType), client, longType);
        assertReturnType(math, "addExact", List.of(longType, longType), client, longType);
        assertReturnType(math, "addExact", List.of(intType, intType), client, intType);
        assertReturnType(math, "subtractExact", List.of(longType, longType), client, longType);
        assertReturnType(math, "negateExact", List.of(longType), client, longType);
        assertReturnType(math, "incrementExact", List.of(intType), client, intType);
        assertReturnType(math, "decrementExact", List.of(longType), client, longType);
        assertReturnType(math, "toIntExact", List.of(longType), client, intType);
        assertReturnType(math, "floorDiv", List.of(intType, intType), client, intType);
        assertReturnType(math, "floorDiv", List.of(longType, longType), client, longType);
        assertReturnType(math, "floorMod", List.of(longType, longType), client, longType);

        KeYJavaType longClass = javaInfo.getKeYJavaType("java.lang.Long");
        assertReturnType(longClass, "compare", List.of(longType, longType), client, intType);
        assertReturnType(longClass, "signum", List.of(longType), client, intType);
    }

    private static void assertReturnType(KeYJavaType classType, String methodName,
            List<KeYJavaType> signature, KeYJavaType context, KeYJavaType expected) {
        IProgramMethod method =
            javaInfo.getProgramMethod(classType, methodName, signature, context);
        assertNotNull(method, () -> "could not resolve " + methodName + signature);
        assertEquals(expected, method.getReturnType(),
            () -> "unexpected return type of " + methodName + signature);
    }

    @Test
    @Timeout(600)
    void provesAllClientContracts() throws Exception {
        var contracts = initConfig.getServices().getSpecificationRepository().getAllContracts();
        int proved = 0;
        var failures = new ArrayList<String>();
        for (Contract contract : contracts) {
            if (contract.isAuxiliary() || !isClientContract(contract)) {
                continue;
            }
            Proof proof = environment.createProof(contract.createProofObl(initConfig));
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();
            if (!proof.closed()) {
                failures.add("proof did not close for contract " + contract.getName() + " ("
                    + proof.openGoals().size() + " open goals, first: "
                    + proof.openGoals().head().sequent() + ")");
            }
            proved++;
        }
        assertTrue(failures.isEmpty(), () -> String.join("\n", failures));
        assertTrue(proved > 0, "no MathExactClient contracts were found");
    }

    private static boolean isClientContract(Contract contract) {
        return contract.getTarget().getContainerType().getJavaType().getName()
                .equals("MathExactClient");
    }
}
