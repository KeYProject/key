/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import de.uka.ilkd.key.logic.op.JOperatorSV;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.sort.GenericSort;

import org.key_project.logic.Name;
import org.key_project.logic.TerminalSyntaxElement;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.DefaultImmutableSet;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Regression tests for lazy failure messages on taclet prefix lookups.
 */
class TacletAppLazyMessageTest {

    private static final class SentinelSchemaVariable extends JOperatorSV
            implements TerminalSyntaxElement {
        private boolean stringified;

        private SentinelSchemaVariable() {
            super(new Name("sentinel"), new GenericSort(new Name("sentinelSort")), true, false);
        }

        @Override
        public String toString() {
            stringified = true;
            throw new AssertionError("schema variable must not be stringified on success");
        }
    }

    @Test
    void requirePrefixDoesNotFormatSchemaVariableWhenPrefixExists() {
        SentinelSchemaVariable sentinel = new SentinelSchemaVariable();
        TacletPrefix expected = new TacletPrefix(DefaultImmutableSet.nil(), false);

        TacletPrefix result = TacletApp.requirePrefix(sv -> expected, sentinel);

        assertSame(expected, result);
        assertFalse(sentinel.stringified);
    }

    @Test
    void requirePrefixReportsSchemaVariableWhenPrefixIsMissing() {
        SchemaVariable sv = SchemaVariableFactory.createTermSV(new Name("b"),
            new GenericSort(new Name("sentinelSort")));

        NullPointerException exception = assertThrows(NullPointerException.class,
            () -> TacletApp.requirePrefix(lookup -> null, sv));

        assertEquals("taclet has no prefix for schema variable b", exception.getMessage());
    }
}
