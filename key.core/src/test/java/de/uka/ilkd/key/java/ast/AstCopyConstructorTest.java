/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2,
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast;

import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.java.ast.reference.ArrayReference;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.SuperConstructorReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.Else;
import de.uka.ilkd.key.java.ast.statement.EmptyStatement;
import de.uka.ilkd.key.java.ast.statement.If;
import de.uka.ilkd.key.java.ast.statement.JmlAssert;
import de.uka.ilkd.key.java.ast.statement.MethodBodyStatement;
import de.uka.ilkd.key.java.ast.statement.Then;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.rule.TacletForTests;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLAssertStatement;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.njml.JmlFacade;
import de.uka.ilkd.key.speclang.njml.JmlParser;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Verifies typed AST copy constructors replace children while preserving source metadata and
 * auxiliary or derived state.
 */
public class AstCopyConstructorTest {

    private Services services;
    private KeYJavaType objectType;

    @BeforeEach
    void setUp() {
        services = TacletForTests.services();
        objectType = services.getJavaInfo().getJavaLangObject();
    }

    @Test
    void ifCopyReplacesChildrenAndKeepsMetadata() {
        PositionInfo position = position();
        Comment comment = new SingleLineComment("if-comment");
        Expression firstCondition = BooleanLiteral.TRUE;
        Expression secondCondition = BooleanLiteral.FALSE;
        Statement firstThen = new EmptyStatement();
        Statement secondThen = new EmptyStatement();
        Else elseBranch = new Else(new EmptyStatement());

        If source = new If(position, List.of(comment), firstCondition, new Then(firstThen),
            elseBranch);
        Then replacementThen = new Then(secondThen);
        If copy = new If(source, secondCondition, replacementThen, null);

        assertSame(secondCondition, copy.getExpression());
        assertSame(replacementThen, copy.getThen());
        assertSame(secondThen, copy.getThen().getBody());
        assertNull(copy.getElse());
        assertSame(position, copy.getPositionInfo());
        assertSame(comment, copy.getComments()[0]);
    }

    @Test
    void statementBlockCopyReplacesBodyAndKeepsMetadata() {
        PositionInfo position = position();
        Comment comment = new SingleLineComment("block-comment");
        TextualJMLConstruct construct = new TestJmlConstruct();
        StatementBlock source = new StatementBlock(position, List.of(comment),
            ImmutableList.of(new EmptyStatement()), ImmutableList.of(construct));

        StatementBlock copy =
            new StatementBlock(source, ImmutableList.of(new EmptyStatement(), new EmptyStatement()));

        assertEquals(2, copy.getBody().size());
        assertSame(position, copy.getPositionInfo());
        assertSame(comment, copy.getComments()[0]);
        assertEquals(1, copy.getAttachedJml().size());
        assertSame(construct, copy.getAttachedJml().head());
        assertEquals(source.getPrefixLength(), copy.getPrefixLength());
        assertSame(source.getInnerMostMethodFrame(), copy.getInnerMostMethodFrame());
    }

    @Test
    void expressionsCopyReplaceChildrenAndKeepOrderedPrefix() {
        TypeRef objectRef = new TypeRef(objectType);
        LocationVariable prefix = variable("q");
        LocationVariable replacementPrefix = variable("r");
        Expression firstArgument = BooleanLiteral.TRUE;
        Expression secondArgument = BooleanLiteral.FALSE;

        New newSource = new New(new Expression[] { firstArgument }, objectRef, prefix);
        New newCopy = new New(newSource, ImmutableList.of(secondArgument), objectRef,
            replacementPrefix);
        assertSame(replacementPrefix, newCopy.getReferencePrefix());
        assertSame(secondArgument, newCopy.getChildAt(2));

        New newCopyWithoutPrefix =
            new New(newSource, ImmutableList.of(secondArgument), objectRef, null);
        assertNull(newCopyWithoutPrefix.getReferencePrefix());
        assertSame(secondArgument, newCopyWithoutPrefix.getChildAt(1));

        ArrayReference arraySource =
            new ArrayReference(prefix, new Expression[] { firstArgument });
        ArrayReference arrayCopy = new ArrayReference(arraySource, replacementPrefix,
            ImmutableList.of(secondArgument, secondArgument));
        assertSame(replacementPrefix, arrayCopy.getReferencePrefix());
        assertEquals(2, arrayCopy.getDimensionExpressions().size());
        assertSame(secondArgument, arrayCopy.getDimensionExpressions().get(0));

        SuperConstructorReference superSource =
            new SuperConstructorReference(prefix, new Expression[] { firstArgument });
        SuperConstructorReference superCopy = new SuperConstructorReference(superSource,
            replacementPrefix, ImmutableList.of(secondArgument));
        assertSame(replacementPrefix, superCopy.getReferencePrefix());
        assertEquals(2, superCopy.getExpressionCount());
        assertSame(replacementPrefix, superCopy.getExpressionAt(0));
        assertSame(secondArgument, superCopy.getExpressionAt(1));

        MethodReference methodSource = new MethodReference(ImmutableList.of(firstArgument),
            new ProgramElementName("hashCode"), prefix, position());
        MethodReference methodCopy = new MethodReference(methodSource,
            ImmutableList.of(secondArgument), new ProgramElementName("toString"),
            replacementPrefix);
        assertSame(replacementPrefix, methodCopy.getReferencePrefix());
        assertEquals("toString", methodCopy.getName());
        assertSame(secondArgument, methodCopy.getArgumentAt(0));
    }

    @Test
    void copyPreservesNonChildFields() {
        PositionInfo position = position();
        KeyAst.Expression condition = new KeyAst.Expression(
            (JmlParser.ExpressionContext) JmlFacade.parseExpr("true"));
        JmlAssert jmlAssert = new JmlAssert(TextualJMLAssertStatement.Kind.ASSERT, "label",
            condition, null, position);
        JmlAssert jmlAssertCopy = new JmlAssert(jmlAssert);
        assertEquals(TextualJMLAssertStatement.Kind.ASSERT, jmlAssertCopy.getKind());
        assertEquals("label", jmlAssertCopy.getOptLabel());
        assertSame(condition, jmlAssertCopy.getCondition());
        assertSame(position, jmlAssertCopy.getPositionInfo());

        IProgramMethod hashCode = services.getJavaInfo().getProgramMethod(objectType, "hashCode",
            ImmutableList.<KeYJavaType>nil(), objectType);
        assertNotNull(hashCode);
        TypeRef objectRef = new TypeRef(objectType);
        IProgramVariable result = variable("result");
        MethodBodyStatement methodBody =
            new MethodBodyStatement(hashCode, objectRef, result, ImmutableList.of());

        MethodBodyStatement compatibleCopy = new MethodBodyStatement(methodBody, result,
            methodBody.getBodySourceAsTypeReference(), methodBody.getMethodReference());
        assertSame(hashCode, compatibleCopy.getProgramMethod(services));
        assertEquals(methodBody.replaceBySpecification(),
            compatibleCopy.replaceBySpecification());

        MethodReference otherMethod = new MethodReference(ImmutableList.of(),
            new ProgramElementName("toString"), objectRef);
        MethodBodyStatement incompatibleCopy = new MethodBodyStatement(methodBody, result,
            methodBody.getBodySourceAsTypeReference(), otherMethod);
        assertNotSame(hashCode, incompatibleCopy.getProgramMethod(services));
        assertEquals("toString", incompatibleCopy.getProgramMethod(services).getName());
    }

    @Test
    void variableSpecificationCopyPreservesTypeAndDimensions() {
        PositionInfo position = position();
        LocationVariable variable = variable("x");
        VariableSpecification source =
            new VariableSpecification(variable, 2, BooleanLiteral.TRUE, objectType, position);
        VariableSpecification copy =
            new VariableSpecification(source, BooleanLiteral.FALSE);

        assertSame(variable, copy.getProgramVariable());
        assertEquals(2, copy.getDimensions());
        assertSame(objectType, copy.getType());
        assertSame(BooleanLiteral.FALSE, copy.getInitializer());
        assertSame(position, copy.getPositionInfo());
    }

    @Test
    void newArrayCopyPreservesDimensionsAndType() {
        PositionInfo position = position();
        TypeRef objectRef = new TypeRef(objectType);
        Expression dimension = BooleanLiteral.TRUE;
        Expression replacementDimension = BooleanLiteral.FALSE;
        NewArray source = new NewArray(position, List.of(), ImmutableList.of(dimension), objectRef,
            objectType, 2, null);
        NewArray copy = new NewArray(source, ImmutableList.of(replacementDimension), objectRef,
            null);

        assertEquals(2, copy.getDimensions());
        assertSame(objectType, copy.getKeYJavaType());
        assertEquals(1, copy.getExpressionCount());
        assertSame(replacementDimension, copy.getExpressionAt(0));
        assertSame(position, copy.getPositionInfo());
        assertTrue(copy.getArrayInitializer() == null);
    }

    private static PositionInfo position() {
        return new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
    }

    private static LocationVariable variable(String name) {
        return new LocationVariable(new ProgramElementName(name),
            new TypeRef(TacletForTests.services().getJavaInfo().getJavaLangObject()));
    }

    private static final class TestJmlConstruct extends TextualJMLConstruct {
        TestJmlConstruct() {
            super(ImmutableList.nil());
        }
    }
}
