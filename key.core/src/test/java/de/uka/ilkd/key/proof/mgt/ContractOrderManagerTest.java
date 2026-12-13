/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.mgt;

import java.util.List;

import de.uka.ilkd.key.proof.mgt.ContractOrderManager.ContractMode;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.Test;

class ContractOrderManagerTest {

    private static ContractOrderManager order(String... lines) {
        return ContractOrderManager.fromLines(List.of(lines));
    }

    @Test
    void parsesLevelsCommentsAndBlankLines() {
        ContractOrderManager manager =
            order("# first level", "A", "", "# second level", "B", "C", "", "D");

        Assertions.assertEquals(0, manager.levelOf("A"));
        Assertions.assertEquals(1, manager.levelOf("B"));
        Assertions.assertEquals(1, manager.levelOf("C"));
        Assertions.assertEquals(2, manager.levelOf("D"));
    }

    @Test
    void unlistedContractsGetTheHighestLevel() {
        ContractOrderManager manager = order("A", "", "B");

        Assertions.assertEquals(2, manager.levelOf("unlisted"));
        Assertions.assertEquals(ContractMode.UNRESTRICTED, manager.mayUse("unlisted", "A"));
        Assertions.assertEquals(ContractMode.WITH_MEASURED_BY, manager.mayUse("A", "unlisted"));
    }

    @Test
    void higherLevelMayUseLowerLevelUnrestricted() {
        ContractOrderManager manager = order("A", "", "B");

        Assertions.assertEquals(ContractMode.WITH_MEASURED_BY, manager.mayUse("A", "B"));
        Assertions.assertEquals(ContractMode.UNRESTRICTED, manager.mayUse("B", "A"));
    }

    @Test
    void sameLevelRequiresMeasuredBy() {
        ContractOrderManager manager = order("A", "", "B", "C");

        Assertions.assertEquals(ContractMode.WITH_MEASURED_BY, manager.mayUse("B", "C"));
        Assertions.assertEquals(ContractMode.WITH_MEASURED_BY, manager.mayUse("C", "B"));
    }

    @Test
    void commentsWithLeadingWhitespaceAreIgnored() {
        ContractOrderManager manager = order("   # comment", "A");

        Assertions.assertEquals(0, manager.levelOf("A"));
        Assertions.assertEquals(1, manager.levelOf("unlisted"));
    }

    @Test
    void nullNamesAreForbidden() {
        ContractOrderManager manager = order("A");

        Assertions.assertEquals(ContractMode.FORBIDDEN, manager.mayUse(null, "A"));
        Assertions.assertEquals(ContractMode.FORBIDDEN, manager.mayUse("A", null));
    }
}
