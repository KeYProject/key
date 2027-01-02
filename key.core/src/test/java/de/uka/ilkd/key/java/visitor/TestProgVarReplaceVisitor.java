/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.SingleLineComment;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.Modifier;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.SuperConstructorReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.Assert;
import de.uka.ilkd.key.java.ast.statement.Break;
import de.uka.ilkd.key.java.ast.statement.EmptyStatement;
import de.uka.ilkd.key.java.ast.statement.SynchronizedBlock;
import de.uka.ilkd.key.java.ast.statement.Try;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.metaconstruct.ProgramTransformer;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * Tests that {@link ProgVarReplaceVisitor} keeps and renames the prefix of a node when it rebuilds
 * the node. The prefix {@code q} is replaced by {@code r} and the argument {@code a} by {@code b}.
 */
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
        object = services.getJavaInfo().getJavaLangObject();
        final KeYJavaType intType = services.getJavaInfo().getKeYJavaType("int");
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
        return visitor.result();
    }

    @Test
    public void qualifierOfSuperConstructorCallIsKept() {
        final SuperConstructorReference result = (SuperConstructorReference) replaced(
            new SuperConstructorReference(q, new Expression[] { a }));
        assertSame(r, result.getReferencePrefix());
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
        assertSame(r, result.getReferencePrefix());
        assertSame(b, result.getArguments().get(0));
    }

    @Test
    public void receiverOfMethodCallIsKept() {
        final MethodReference result =
            (MethodReference) replaced(KeYJavaASTFactory.methodCall(q, "hashCode", a));
        assertSame(r, result.getReferencePrefix());
        assertSame(b, result.getArguments().get(0));
    }

    @Test
    public void replacementPreservesPositionAndComments() {
        PositionInfo position = new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
        Comment comment = new SingleLineComment("keep me");
        New source = new New(position, List.of(comment), ImmutableList.of(q), new TypeRef(object),
            null, null);

        New result = (New) replaced(source);

        assertSame(position, result.getPositionInfo());
        assertSame(comment, result.getComments().get(0));
        assertSame(r, result.getChildAt(1));
    }

    @Test
    public void replacementWithoutPositionPreservationResetsPosition() {
        PositionInfo position = new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
        New source = new New(position, List.of(), ImmutableList.of(q), new TypeRef(object), null,
            null);

        ProgramElementReplacer replacer =
            new ProgramElementReplacer(source, TacletForTests.services());
        ProgramElement result = replacer.replace(q, r);

        assertSame(PositionInfo.UNDEFINED, result.getPositionInfo());
    }

    @Test
    public void orderedExpressionsNotSwapped() {
        Assert source = new Assert(q, a, PositionInfo.UNDEFINED);

        Assert result = (Assert) replaced(source);

        assertSame(r, result.getCondition());
        assertSame(b, result.getMessage());
    }

    @Test
    public void schemaListReplacementKeepsAllStatements() {
        Break first = new Break(new ProgramElementName("first"));
        Break second = new Break(new ProgramElementName("second"));
        ProgramTransformer transformer = new ProgramTransformer(new Name("split"),
            new EmptyStatement()) {
            @Override
            public ImmutableList<ProgramElement> getArguments() {
                return ImmutableList.nil();
            }

            @Override
            public ProgramElement[] transform(ProgramElement pe, Services services,
                    SVInstantiations svInst) {
                return new ProgramElement[] { first, second };
            }
        };
        StatementBlock source =
            new StatementBlock(ImmutableList.<Statement>of(transformer));

        ProgramReplaceVisitor visitor =
            new ProgramReplaceVisitor(source, services, SVInstantiations.EMPTY_SVINSTANTIATIONS);
        visitor.start();
        StatementBlock result = assertInstanceOf(StatementBlock.class, visitor.result());

        assertEquals(2, result.getChildCount());
        assertSame(first, result.getChildAt(0));
        assertSame(second, result.getChildAt(1));
    }

    @Test
    public void nullTransformerResultIsDropped() {
        ProgramTransformer transformer = new ProgramTransformer(new Name("noop"),
            new EmptyStatement()) {
            @Override
            public ImmutableList<ProgramElement> getArguments() {
                return ImmutableList.nil();
            }

            @Override
            public ProgramElement[] transform(ProgramElement pe, Services services,
                    SVInstantiations svInst) {
                return null;
            }
        };
        StatementBlock source =
            new StatementBlock(ImmutableList.<Statement>of(transformer));

        ProgramReplaceVisitor visitor =
            new ProgramReplaceVisitor(source, services, SVInstantiations.EMPTY_SVINSTANTIATIONS);
        visitor.start();
        StatementBlock result = assertInstanceOf(StatementBlock.class, visitor.result());

        assertEquals(0, result.getChildCount());
    }

    @Test
    public void anonymousClassNewReplacementKeepsArgumentsAndBody() {
        ClassDeclaration anonymousClass = new ClassDeclaration(new Modifier[0],
            new ProgramElementName("Anon"), null, new ProgramElementName("Anon"), null,
            new MemberDeclaration[0], false, false);
        PositionInfo position = new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
        New source = new New(position, List.of(), ImmutableList.of(q), new TypeRef(object),
            anonymousClass, null);

        New result = (New) replaced(source);

        assertSame(r, result.getChildAt(1));
        assertSame(anonymousClass, result.getClassDeclaration());
    }

    @Test
    public void synchronizedBlockReplacementResetsPosition() {
        PositionInfo position = new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
        SynchronizedBlock source = new SynchronizedBlock(position, List.of(), q,
            new StatementBlock(), null, 0);

        ProgramElementReplacer replacer =
            new ProgramElementReplacer(source, TacletForTests.services());
        ProgramElement result = replacer.replace(q, r);

        assertSame(PositionInfo.UNDEFINED, result.getPositionInfo());
    }

    @Test
    public void variableSpecificationUsesReplacementVariableType() {
        KeYJavaType intType = services.getJavaInfo().getKeYJavaType("int");
        VariableSpecification source = new VariableSpecification(PositionInfo.UNDEFINED, List.of(),
            null, q, 0, intType);

        ProgramElementReplacer replacer =
            new ProgramElementReplacer(source, TacletForTests.services());
        VariableSpecification result = (VariableSpecification) replacer.replace(q, r);

        assertSame(r, result.getProgramVariable());
        assertSame(r.getKeYJavaType(), result.getType());
    }

    @Test
    public void tryReplacementResetsPosition() {
        PositionInfo position = new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
        EmptyStatement oldStatement = new EmptyStatement();
        EmptyStatement newStatement = new EmptyStatement();
        Try source = new Try(position, List.of(),
            new StatementBlock(ImmutableList.<Statement>of(oldStatement)), ImmutableList.of(),
            null, 0);

        ProgramElementReplacer replacer =
            new ProgramElementReplacer(source, TacletForTests.services());
        ProgramElement result = replacer.replace(oldStatement, newStatement);

        assertSame(PositionInfo.UNDEFINED, result.getPositionInfo());
    }
}
