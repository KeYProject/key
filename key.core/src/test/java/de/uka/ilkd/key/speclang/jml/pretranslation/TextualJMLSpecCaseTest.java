/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.speclang.njml.JmlFacade;
import de.uka.ilkd.key.speclang.njml.LabeledParserRuleContext;

import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;

/**
 * Tests that the parameter names of a {@link TextualJMLSpecCase} are part of its copies and of
 * its equality.
 */
class TextualJMLSpecCaseTest {

    private static TextualJMLSpecCase specCaseWithParameter(String name) {
        TextualJMLSpecCase specCase =
            new TextualJMLSpecCase(ImmutableList.of(), Behavior.NORMAL_BEHAVIOR);
        specCase.addClause(TextualJMLSpecCase.ClauseHd.ENSURES,
            new LabeledParserRuleContext(JmlFacade.parseExpr(name + " == 1")));
        specCase.setParameterNames(ImmutableList.of(name));
        return specCase;
    }

    @Test
    void copiesKeepTheParameterNames() {
        TextualJMLSpecCase specCase = specCaseWithParameter("v");
        assertEquals(List.of("v"),
            Objects.requireNonNull(specCase.copy().getParameterNames(), "parameter names")
                    .toList());
        assertEquals(List.of("v"),
            Objects.requireNonNull(new TextualJMLSpecCase(specCase).getParameterNames(),
                "parameter names").toList());
        assertEquals(specCase, specCase.copy());
    }

    @Test
    void specificationCasesWithOtherParameterNamesDiffer() {
        TextualJMLSpecCase specCase = specCaseWithParameter("v");
        TextualJMLSpecCase renamed = specCase.copy();
        renamed.setParameterNames(ImmutableList.of("w"));
        assertNotEquals(specCase, renamed);
    }
}
