/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.net.URISyntaxException;
import java.net.URL;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.HashSet;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Stream;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.ProgramMethod;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.util.KeYTypeUtil;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

class FinalFieldCodeValidatorTest {

    @TestFactory
    public Stream<DynamicTest> testCodeValidatorParse()
            throws ProblemLoaderException, URISyntaxException {
        return testContracts(false, "final/shouldparse");
    }

    @TestFactory
    public Stream<DynamicTest> testCodeValidatorFail()
            throws ProblemLoaderException, URISyntaxException {
        return testContracts(true, "final/shouldfail");
    }

    private Stream<DynamicTest> testContracts(boolean shouldfail, String directory)
            throws ProblemLoaderException, URISyntaxException {
        URL url = Objects.requireNonNull(getClass().getResource(directory),
            directory + " not found.");
        assert "file".equals(url.getProtocol()) : "Test cases must be in file system";
        Path dir = Paths.get(url.toURI());
        KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(dir, null, null, null);

        var kjts = env.getJavaInfo().getAllKeYJavaTypes();
        Set<Contract> contracts = new HashSet<>();
        for (KeYJavaType type : kjts) {
            if (!KeYTypeUtil.isLibraryClass(type)) {
                SpecificationRepository specRepo = env.getSpecificationRepository();
                for (Contract c : specRepo.getAllContracts()) {
                    var target = c.getTarget();
                    if (target instanceof ProgramMethod pm &&
                            pm.isConstructor() &&
                            !KeYTypeUtil.isLibraryClass(pm.getContainerType())) {
                        contracts.add(c);
                    }
                }
            }
        }
        if (shouldfail)
            return contracts.stream()
                    .map(c -> DynamicTest.dynamicTest("Illegal constructor " + c.getName(),
                        () -> Assertions.assertThrowsExactly(
                            FinalFieldCodeValidator.FinalViolationException.class,
                            () -> testConstructor(c, env))));
        else
            return contracts.stream()
                    .map(c -> DynamicTest.dynamicTest("Legal constructor " + c.getName(),
                        () -> testConstructor(c, env)));
    }

    private void testConstructor(Contract c, KeYEnvironment<?> env)
            throws ProofInputException {
        try {
            // System.out.println("Contract id: " + c.getName());
            ContractPO po = c.createProofObl(env.getInitConfig());
            env.createProof(po);
        } catch (FinalFieldCodeValidator.FinalViolationException fex) {
            System.err.println("Position: " + fex.getLocation());
            fex.printStackTrace();
            throw fex;
        }
    }
}
