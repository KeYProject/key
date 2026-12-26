/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.TacletForTests;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Regression tests for context-free JML expression parsing without a specification class.
 */
class JmlIOTest {

    @Test
    void parseTrueWithoutClassType() {
        Services services = TacletForTests.services();
        JmlIO io = new JmlIO(services).classType(null).specMathMode(SpecMathMode.BIGINT);

        JTerm term = io.parseExpression("true");

        assertEquals(services.getTermBuilder().tt(), term);
    }

    @Test
    void parseArithmeticWithoutClassType() {
        Services services = TacletForTests.services();
        JmlIO io = new JmlIO(services).classType(null).specMathMode(SpecMathMode.BIGINT);

        JTerm term = io.parseExpression("1 + 1");

        assertNotNull(term);
    }
}
