/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.label;

import java.util.Arrays;
import java.util.Objects;

import de.uka.ilkd.key.util.HelperClassForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests for the origin term label
 */
class OriginTermLabelTest {
    @Test
    public void testOriginTermLabelContainingRuleNamesWithSpaces() {
        // test for issue #3286
        OriginTermLabelFactory factory = new OriginTermLabelFactory();

        OriginTermLabel label = null;
        try {
            label = factory.parseInstance(Arrays.stream(new String[] {
                "User_Interaction @ node 0 (Test Test)", "[]" }).toList(),
                HelperClassForTests.createServices());
        } catch (TermLabelException e) {
            fail(e);
        }
        OriginTermLabel parsed = Objects.requireNonNull(label, "No parser error, and a label");
        assertEquals(OriginTermLabel.SpecType.USER_INTERACTION, parsed.getOrigin().specType);
    }
}
