/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Regression tests for lazy failure messages in {@link MethodCall}.
 */
class MethodCallLazyMessageTest {

    private static final class SentinelMethodReference extends MethodReference {
        private boolean stringified;

        private SentinelMethodReference(MethodReference original) {
            super(original.getArguments(), original.getMethodName(), original.getReferencePrefix());
        }

        @Override
        public String toString() {
            stringified = true;
            throw new AssertionError("method reference must not be stringified on success");
        }
    }

    @Test
    void transformDoesNotFormatMethodReferenceWhenImplementationExists() {
        Services services = TacletForTests.services();
        StatementBlock block = (StatementBlock) services.getJavaService()
                .readBlockWithEmptyContext("{ java.lang.System.exit(0); }", null).program();
        MethodReference call = (MethodReference) block.getStatementAt(0);
        SentinelMethodReference sentinel = new SentinelMethodReference(call);
        ProgramSV ec = SchemaVariableFactory.createProgramSV(
            new ProgramElementName("#ec"), ProgramSVSort.EXECUTIONCONTEXT, false);
        MethodCall methodCall = new MethodCall(ec, null, sentinel);

        ProgramElement[] result = assertDoesNotThrow(
            () -> methodCall.transform(sentinel, services,
                SVInstantiations.EMPTY_SVINSTANTIATIONS));

        assertNotNull(result);
        assertEquals(1, result.length);
        assertFalse(sentinel.stringified);
    }

    @Test
    void transformReportsMissingImplementationInNullPointerException() {
        Services services = TacletForTests.services();
        StatementBlock block = (StatementBlock) services.getJavaService()
                .readBlockWithEmptyContext("{ java.lang.System.noSuchMethod(); }", null).program();
        MethodReference call = (MethodReference) block.getStatementAt(0);
        ProgramSV ec = SchemaVariableFactory.createProgramSV(
            new ProgramElementName("#ec"), ProgramSVSort.EXECUTIONCONTEXT, false);
        MethodCall methodCall = new MethodCall(ec, null, call);

        NullPointerException exception = assertThrows(NullPointerException.class,
            () -> methodCall.transform(call, services, SVInstantiations.EMPTY_SVINSTANTIATIONS));

        assertEquals("methodcall:No implementation available for " + call,
            exception.getMessage());
    }
}
