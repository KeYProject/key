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
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Regression tests for {@link MethodCall} when the execution context is absent.
 */
class MethodCallNullExecutionContextTest {

    /**
     * A static method call with an explicit type prefix does not need an execution context; the
     * missing context instantiation must resolve the called method instead of throwing a
     * {@link NullPointerException}.
     */
    @Test
    void staticMethodCallWithoutExecutionContextResolves() {
        Services services = TacletForTests.services();
        StatementBlock block = (StatementBlock) services.getJavaService()
                .readBlockWithEmptyContext("{ java.lang.System.exit(0); }", null).program();
        MethodReference call = (MethodReference) block.getStatementAt(0);
        ProgramSV ec = SchemaVariableFactory.createProgramSV(
            new ProgramElementName("#ec"), ProgramSVSort.EXECUTIONCONTEXT, false);
        MethodCall methodCall = new MethodCall(ec, null, call);

        ProgramElement[] result = assertDoesNotThrow(
            () -> methodCall.transform(call, services, SVInstantiations.EMPTY_SVINSTANTIATIONS));

        assertNotNull(result);
        assertEquals(1, result.length);
    }
}
