/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.Objects;

import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.expression.UnaryAssignment;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.PosInProgram;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.util.ExtList;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;


public class TestContextStatementBlock {

    @Nullable
    JavaBlock blockOne;

    @BeforeEach
    public void setUp() {
        Services services = TacletForTests.services();
        JavaService c2k = services.getJavaService();
        blockOne = c2k.readBlock("{int a=1; {int b=3; b++;} a++;}", c2k.createEmptyContext(), null);
    }

    @AfterEach
    public void tearDown() {
        blockOne = null;
    }

    @Test
    public void testContextTermInstantiation() {
        final JavaBlock block =
            Objects.requireNonNull(blockOne, "set up in @BeforeEach setUp()");
        ExtList statementList = new ExtList();
        StatementBlock stContainer = (StatementBlock) block.program();
        int size = stContainer.getChildCount();
        assertEquals(3, size, "Wrong size. Should have only 3 children");
        PosInProgram prefixEnd = PosInProgram.TOP.down(0);
        assertTrue(
            PosInProgram.getProgramAt(prefixEnd,
                block.program()) instanceof LocalVariableDeclaration,
            "Prefix should end with an assignment");
        PosInProgram suffixStart = PosInProgram.TOP.down(2);
        assertTrue(
            PosInProgram.getProgramAt(suffixStart, block.program()) instanceof UnaryAssignment uo
                    && uo.getKind() == UnaryAssignment.UnaryAssignmentKind.POST_INCREMENT,
            "Suffix should start with an ++");
        for (int i = size - 2; i >= 1; i--) {
            statementList.add(stContainer.getChildAt(i));
        }

    }


}
