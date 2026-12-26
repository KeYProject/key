/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * @author Alexander Weigl
 * @version 1 (30.05.19)
 */
@SuppressWarnings("auxiliaryclass") // KeyboardTacletModel is an auxiliary class in
// KeyboardTacletExtension.java
public class KeyboardTacletTest {

    @Test
    public void prefixTest() {
        assertEquals(3, KeyboardTacletModel.getPrefixLength("andLeft", "andRight"));
        assertEquals(3, KeyboardTacletModel.getPrefixLength("cut", "cut_direct"));
        assertEquals(0, KeyboardTacletModel.getPrefixLength("andLeft", "impRight"));


        List<String> keywords =
            Arrays.asList("cut", "cut_direct", "andLeft", "andRight", "impRight");

        assertEquals(3, KeyboardTacletModel.getClashFreePrefix("impLeft", keywords));

        Map<String, String> table = KeyboardTacletModel.buildPrefixTable(keywords);
        Set<String> tableKeys = new HashSet<>(table.keySet());
        List<String> prefixes = tableKeys.stream().sorted().toList();
        assertEquals("[andL, andR, cut, cut_, i]", prefixes.toString());
    }
}
