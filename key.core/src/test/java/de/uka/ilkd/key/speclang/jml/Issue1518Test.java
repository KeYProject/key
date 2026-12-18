/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.speclang.njml.JmlTermFactory;
import de.uka.ilkd.key.speclang.njml.SpecMathMode;
import de.uka.ilkd.key.speclang.translation.SLExceptionFactory;
import de.uka.ilkd.key.speclang.translation.SLExpression;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Regression tests for issue #1518: a {@code null} literal in a JML expression must carry the
 * null type, so that model methods and conditionals can be typed.
 */
class Issue1518Test {

    @Test
    void nullArgumentToModelMethodResolves() throws Exception {
        Path problem = Path.of(
            Issue1518Test.class.getResource("/testcase/issues/1518/problem.key").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(problem, null, null, null),
            "multiplicity(null) must resolve to the model method");
    }

    @Test
    void nullBranchOfConditionalResolves() throws Exception {
        Path javaFile = Path.of(Issue1518Test.class
                .getResource("/testcase/issues/1518/ExampleConditional.java").toURI());
        assertDoesNotThrow(() -> KeYEnvironment.load(javaFile),
            "a null branch of a conditional must take the type of the other branch");
    }

    @Test
    void primitiveBranchOfConditionalIsBoxed() throws Exception {
        Path problem = Path.of(
            Issue1518Test.class.getResource("/testcase/issues/1518/problem.key").toURI());
        var services = KeYEnvironment.load(problem, null, null, null).getServices();
        var tb = services.getTermBuilder();
        var factory = new JmlTermFactory(new SLExceptionFactory(problem.toUri(), 1, 1), services,
            SpecMathMode.JAVA);

        var condition = new SLExpression(tb.TRUE());
        var nullLiteral = new SLExpression(tb.NULL(), services.getJavaInfo().getNullType());
        var integerLiteral = new SLExpression(tb.zTerm(42),
            services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_INT));
        var integerWrapper = services.getJavaInfo().getKeYJavaType("java.lang.Integer");
        assertNotNull(integerWrapper, "java.lang.Integer must be part of the Java model");

        // JLS 15.25: "cond ? null : 42" and "cond ? 42 : null" both have type Integer
        assertEquals(integerWrapper, factory.ite(condition, nullLiteral, integerLiteral).getType());
        assertEquals(integerWrapper, factory.ite(condition, integerLiteral, nullLiteral).getType());
    }
}
