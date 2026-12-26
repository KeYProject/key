/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.proof.init.JavaProfile;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNull;

/**
 * Tests the nullable type resolution contract of {@link VariableReference}.
 */
class VariableReferenceTest {
    @Test
    void schematicFieldReferenceWithoutTypeReturnsNullWithoutExecutionContext() {
        var schemaVariable = SchemaVariableFactory.createProgramSV(
            new ProgramElementName("field"), ProgramSVSort.VARIABLE, false);
        var reference = new SchematicFieldReference(schemaVariable, new ThisReference());
        Services services = new Services(JavaProfile.getDefaultProfile());

        assertNull(reference.getKeYJavaType(services, null));
    }
}
