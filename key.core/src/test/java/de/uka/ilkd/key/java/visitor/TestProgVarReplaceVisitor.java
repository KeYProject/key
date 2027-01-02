/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.SuperConstructorReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.rule.TacletForTests;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * Tests that {@link ProgVarReplaceVisitor} keeps and renames the prefix of a node when it rebuilds
 * the node. The prefix {@code q} is replaced by {@code r} and the argument {@code a} by {@code b}.
 */
// The test assumes the loaded Java model is fully initialised (non-null lookups), and the
// fixtures are assigned in @BeforeEach, which the Initialization Checker cannot see.
@SuppressWarnings({ "NullAway", "initialization.field.uninitialized" })
public class TestProgVarReplaceVisitor {
    private Services services;
    private KeYJavaType object;
    private LocationVariable q;
    private LocationVariable r;
    private LocationVariable a;
    private LocationVariable b;
    private Map<LocationVariable, LocationVariable> replacement;

    @BeforeEach
    public void setUp() {
        services = TacletForTests.services();
        object = Objects.requireNonNull(services.getJavaInfo().getJavaLangObject(),
            "java.lang.Object must be part of the loaded Java model");
        final KeYJavaType intType = Objects.requireNonNull(
            services.getJavaInfo().getKeYJavaType("int"), "the primitive type int must be known");
        q = variable("q", object);
        r = variable("r", object);
        a = variable("a", intType);
        b = variable("b", intType);
        replacement = new LinkedHashMap<>();
        replacement.put(q, r);
        replacement.put(a, b);
    }

    private static LocationVariable variable(String name, KeYJavaType type) {
        return new LocationVariable(new ProgramElementName(name), new TypeRef(type));
    }

    private ProgramElement replaced(ProgramElement element) {
        final ProgVarReplaceVisitor visitor =
            new ProgVarReplaceVisitor(element, replacement, services);
        visitor.start();
        return Objects.requireNonNull(visitor.result(),
            "the visitor must have rebuilt the given element");
    }

    @Test
    public void qualifierOfSuperConstructorCallIsKept() {
        final SuperConstructorReference result = (SuperConstructorReference) replaced(
            new SuperConstructorReference(q, new Expression[] { a }));
        assertSame(r, Objects.requireNonNull(result.getReferencePrefix()));
        assertEquals(1, result.getArguments().size());
        assertSame(b, result.getArguments().get(0));
    }

    @Test
    public void superConstructorCallWithoutQualifierHasNone() {
        final SuperConstructorReference result = (SuperConstructorReference) replaced(
            new SuperConstructorReference(new Expression[] { a }));
        assertNull(result.getReferencePrefix());
        assertSame(b, result.getArguments().get(0));
    }

    @Test
    public void qualifierOfInstanceCreationIsKept() {
        final New result =
            (New) replaced(new New(new Expression[] { a }, new TypeRef(object), q));
        assertSame(r, Objects.requireNonNull(result.getReferencePrefix()));
        assertSame(b, result.getArguments().get(0));
    }

    @Test
    public void receiverOfMethodCallIsKept() {
        final MethodReference result =
            (MethodReference) replaced(KeYJavaASTFactory.methodCall(q, "hashCode", a));
        assertSame(r, Objects.requireNonNull(result.getReferencePrefix()));
        assertSame(b, result.getArguments().get(0));
    }
}
