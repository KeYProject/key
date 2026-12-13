/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.io.File;
import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.init.ProofInputException;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

public class ContractLoadingTests {
    // TODO weigl: should use FindResources
    public static final File EXAMPLES_DIR = new File("../key.ui/examples/");

    @Test
    public void sumAndMax() throws ProblemLoaderException {
        final File javaFile =
            new File(EXAMPLES_DIR, "heap/vstte10_01_SumAndMax/src/SumAndMax.java");
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile.toPath());
        Services services = file.getServices();
        Logger LOGGER = LoggerFactory.getLogger(ContractLoadingTests.class);
        for (Contract proofContract : file.getProofContracts()) {
            LOGGER.info(proofContract.getPlainText(services));
        }
    }

    @Test
    public void issues1658() throws ProblemLoaderException {
        final Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("issues/1658/Test.java");
        Assumptions.assumeTrue(Files.exists(javaFile));
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        Assertions.assertFalse(file.getProofContracts().isEmpty());
    }

    @Test
    void issues1717() throws ProblemLoaderException, ProofInputException {
        Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("issues/1717/UnderscoreZero.java");
        Assumptions.assumeTrue(Files.exists(javaFile));
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        Assertions.assertFalse(file.getProofContracts().isEmpty());
        final var contract = file.getProofContracts().getFirst();
        var proof = file.createProof(contract.createProofObl(file.getInitConfig()));
        Assertions.assertNotNull(proof);
    }

    /**
     * Regression test for <a href="https://github.com/KeYProject/key/issues/3717">issue 3717</a>:
     * {@code \values} in a loop contract of an enhanced for loop made loading the specification
     * fail with {@code term has sort: Seq; type has sort: ...}.
     */
    @Test
    void issues3717() throws ProblemLoaderException, ProofInputException {
        Path javaFile = HelperClassForTests.TESTCASE_DIRECTORY.resolve(
            "issues/3717/ValuesInLoopContract.java");
        Assumptions.assumeTrue(Files.exists(javaFile));
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        Assertions.assertFalse(file.getProofContracts().isEmpty());
        var contract = file.getProofContracts().getFirst();
        var proof = file.createProof(contract.createProofObl(file.getInitConfig()));
        Assertions.assertNotNull(proof);
    }

    /**
     * Issue 3937: a depends clause with a visibility modifier adds no contract to the method
     * that follows it.
     */
    @Test
    void issue3937() throws ProblemLoaderException {
        Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("issues/3937/DependsClause.java");
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        long operationContracts =
            file.getServices().getContractRegistry().getAllContracts().stream()
                    .filter(FunctionalOperationContract.class::isInstance)
                    .filter(c -> c.getTarget().name().toString().equals("DependsClause::get"))
                    .count();
        Assertions.assertEquals(1, operationContracts);
    }

    @Test
    public void specMathJavaMathTest() throws ProblemLoaderException {
        final Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("specMath/java/Test.java");
        Assumptions.assumeTrue(Files.exists(javaFile));
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        Assertions.assertFalse(file.getProofContracts().isEmpty());
    }

    @Test
    public void specMathBigintMathTest() throws ProblemLoaderException {
        final Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("specMath/bigint/Test.java");
        Assumptions.assumeTrue(Files.exists(javaFile));
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        Assertions.assertFalse(file.getProofContracts().isEmpty());
    }

    /**
     * Loads the sources of a folder below {@code testcase/specAccess}.
     *
     * @param folder the name of the folder
     * @return the number of contracts in the loaded sources
     * @throws ProblemLoaderException if a specification is rejected
     */
    private static int loadSpecAccess(String folder) throws ProblemLoaderException {
        final Path sources =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("specAccess").resolve(folder);
        final KeYEnvironment<?> env = KeYEnvironment.load(sources);
        try {
            return env.getProofContracts().size();
        } finally {
            env.dispose();
        }
    }

    /**
     * A protected field is accessible outside its package on a receiver of the accessing subclass
     * or of a subclass of it, by its simple name, and as a static field (JLS 6.6.2.1).
     */
    @Test
    void protectedFieldAccessesOfSubclassLoad() throws ProblemLoaderException {
        Assertions.assertTrue(loadSpecAccess("protectedAllowed") > 0);
    }

    /**
     * A protected field is not accessible outside its package on a receiver that has the class
     * declaring the field (JLS 6.6.2.1).
     */
    @Test
    void protectedFieldOnReceiverOfDeclaringClassIsRejected() {
        Assertions.assertThrows(ProblemLoaderException.class,
            () -> loadSpecAccess("protectedOnDeclaringClass"));
    }

    /**
     * The rule for the receiver also holds in a class nested in the accessing subclass
     * (JLS 6.6.2.1).
     */
    @Test
    void protectedFieldOnReceiverOfDeclaringClassIsRejectedInInnerClass() {
        Assertions.assertThrows(ProblemLoaderException.class,
            () -> loadSpecAccess("protectedInInnerClass"));
    }

    /**
     * A named spec case in the JMLtk-native form {@code [behavior] <name>:} must carry its name
     * through to the operation contract: JmlToTextual maps {@code JmlContract.name} to the
     * TextualJMLSpecCase name, and JMLSpecFactory.generateName uses it as the contract's base
     * name instead of the generated default.
     */
    @Test
    public void nameClauseCarriesContractName() throws ProblemLoaderException {
        final Path javaFile =
            HelperClassForTests.TESTCASE_DIRECTORY.resolve("speclang/njml/NameClause.java");
        Assumptions.assumeTrue(Files.exists(javaFile));
        KeYEnvironment<?> file = KeYEnvironment.load(javaFile);
        Assertions.assertTrue(file.getProofContracts().stream()
                .filter(FunctionalOperationContract.class::isInstance)
                .map(FunctionalOperationContract.class::cast)
                .anyMatch(c -> "CaseA".equals(c.getBaseName())),
            "expected a functional operation contract with base name 'CaseA', got: "
                + file.getProofContracts());
    }
}
