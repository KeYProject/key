/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.lang.reflect.Field;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;
import sun.misc.Unsafe;

import static org.junit.jupiter.api.Assertions.assertNull;

/**
 * Regression tests for the nullable contract result of the contract configurator.
 */
class ContractConfiguratorTest {

    private static Services services() {
        return new Services(AbstractProfile.getDefaultProfile());
    }

    @Test
    void computeContractForEmptySelectionReturnsNull() {
        assertNull(ContractSelectionPanel.computeContract(services(), List.of()));
    }

    @Test
    void selectionPanelWithEmptyContractsReturnsNull() {
        ContractSelectionPanel panel = new ContractSelectionPanel(services(), false);
        panel.setContracts(new Contract[0], null);

        assertNull(panel.getContract());
    }

    @Test
    @SuppressWarnings({ "argument.type.incompatible", "NullAway" })
    void configuratorReturnsNullForEmptyContractList() throws Exception {
        // ContractConfigurator is a modal JDialog and cannot be constructed in a headless test
        // environment. Its getContract() only reads the contractPanel field, so allocate the
        // instance without running the dialog constructor and inject a real empty panel.
        Field theUnsafe = Unsafe.class.getDeclaredField("theUnsafe");
        theUnsafe.setAccessible(true);
        Unsafe unsafe = (Unsafe) Objects.requireNonNull(theUnsafe.get(null), "theUnsafe");
        ContractConfigurator configurator =
            (ContractConfigurator) unsafe.allocateInstance(ContractConfigurator.class);

        ContractSelectionPanel panel = new ContractSelectionPanel(services(), false);
        panel.setContracts(new Contract[0], null);
        Field contractPanel = ContractConfigurator.class.getDeclaredField("contractPanel");
        contractPanel.setAccessible(true);
        contractPanel.set(configurator, panel);

        assertNull(configurator.getContract());
    }
}
