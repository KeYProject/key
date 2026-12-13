/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.init.ContractPO;
import de.uka.ilkd.key.proof.mgt.ContractOrderManager;
import de.uka.ilkd.key.rule.VariableConditionAdapter;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.Contract;

import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.sv.SchemaVariable;

/**
 * Restricts the use of a contract to those cases allowed by the
 * {@link ContractOrderManager}. If no contract order is configured, the condition falls back to
 * the standard cycle check in {@link de.uka.ilkd.key.proof.mgt.ProofCorrectnessMgt}.
 * <p>
 * The condition is attached to the contract-axiom taclets generated for model methods. The
 * contract to check is identified by its fully qualified name.
 */
public final class MayUseMethodContractCondition extends VariableConditionAdapter {

    private final String contractName;

    /**
     * Creates the condition for the contract with the given fully qualified name.
     */
    public MayUseMethodContractCondition(String contractName) {
        this.contractName = contractName;
    }

    @Override
    public boolean check(SchemaVariable var, SyntaxElement instCandidate,
            SVInstantiations instMap, Services services) {
        Contract contract =
            services.getSpecificationRepository().getContractByName(contractName);
        if (contract == null) {
            return false;
        }

        if (services.getProof() == null) {
            return true;
        }

        ContractOrderManager manager = ContractOrderManager.tryGetInstance();
        if (manager == null) {
            return services.getProof().mgt().isContractApplicable(contract);
        }

        ContractPO po = services.getSpecificationRepository()
                .getContractPOForProof(services.getProof());
        if (po == null || po.getContract() == null) {
            return true;
        }
        Contract user = po.getContract();
        return switch (manager.mayUse(user, contract)) {
            case FORBIDDEN -> false;
            case WITH_MEASURED_BY -> contract.hasMby();
            case UNRESTRICTED -> true;
        };
    }

    @Override
    public String toString() {
        return "\\mayUseMethodContract[\"" + contractName + "\"]";
    }
}
