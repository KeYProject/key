/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.mgt;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.conditions.MayUseMethodContractCondition;
import de.uka.ilkd.key.speclang.ClassAxiom;
import de.uka.ilkd.key.speclang.ContractAxiom;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.VariableCondition;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.Pair;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.Test;

/**
 * Checks that contract-axiom taclets generated for model methods carry the
 * {@link MayUseMethodContractCondition}, which is what enforces {@code key.contractOrder}.
 */
class ContractOrderIntegrationTest {

    @Test
    void modelMethodContractAxiomCarriesOrderCondition() throws Exception {
        var resource = HelperClassForTests.TESTCASE_DIRECTORY
                .resolve("droppedfeatures/contractorder/ModelMethod.java");
        KeYEnvironment<?> environment = KeYEnvironment.load(resource);
        try {
            var services = environment.getServices();
            var kjt = services.getJavaInfo().getKeYJavaType("ModelMethod");
            Assertions.assertNotNull(kjt);

            var toLimit = DefaultImmutableSet.<Pair<Sort, IObserverFunction>>nil();
            boolean found = false;
            for (ClassAxiom axiom : services.getSpecificationRepository().getClassAxioms(kjt)) {
                if (axiom instanceof ContractAxiom) {
                    for (Taclet taclet : axiom.getTaclets(toLimit, services)) {
                        for (VariableCondition condition : taclet.getVariableConditions()) {
                            if (condition instanceof MayUseMethodContractCondition) {
                                found = true;
                            }
                        }
                    }
                }
            }
            Assertions.assertTrue(found,
                "model-method contract axioms must carry the contract-order condition");
        } finally {
            environment.dispose();
        }
    }
}
