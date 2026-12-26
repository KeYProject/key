/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init.loader;

import java.util.Objects;

import de.uka.ilkd.key.proof.init.*;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.speclang.Contract;

import org.jspecify.annotations.NullMarked;

/**
 * Loader for proof obligation arises from functional block contracts.
 *
 * @author Alexander Weigl
 * @version 1 (28.12.23)
 */
@NullMarked
public class FunctionalBlockContractPOLoader implements ProofObligationLoader {
    /**
     * Instantiates a new proof obligation with the given settings.
     *
     * @param initConfig The already load {@link InitConfig}.
     * @param properties The settings of the proof obligation to instantiate.
     * @return The instantiated proof obligation.
     */
    @Override
    public IPersistablePO.LoadedPOContainer loadFrom(InitConfig initConfig,
            Configuration properties) {
        String contractName =
            Objects.requireNonNull(properties.getString("contract"),
                "Contract name is required");
        int proofNum = 0;
        String baseContractName;
        int ind = -1;
        for (String tag : FunctionalBlockContractPO.TRANSACTION_TAGS.values()) {
            ind = contractName.indexOf("." + tag);
            if (ind > 0) {
                break;
            }
            proofNum++;
        }
        if (ind == -1) {
            baseContractName = contractName;
            proofNum = 0;
        } else {
            baseContractName = contractName.substring(0, ind);
        }
        final Contract contract = initConfig.getServices().getSpecificationRepository()
                .getContractByName(baseContractName);
        if (contract == null) {
            throw new RuntimeException("Contract not found: " + baseContractName);
        } else {
            ProofOblInput po = contract.createProofObl(initConfig);
            return new IPersistablePO.LoadedPOContainer(po, proofNum);
        }
    }

    @Override
    public boolean handles(String identifier) {
        return FunctionalBlockContractPO.class.getName().equals(identifier)
                || FunctionalBlockContractPO.class.getSimpleName().equals(identifier)
                || FunctionalBlockContractPOLoader.class.getSimpleName().equals(identifier)
                || FunctionalBlockContractPOLoader.class.getName().equals(identifier);
    }
}
