/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.CharLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.IntLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.LongLiteral;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperatorKind;
import de.uka.ilkd.key.java.ast.expression.operator.Conditional;
import de.uka.ilkd.key.java.ast.expression.operator.UnaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.UnaryOperatorKind;
import de.uka.ilkd.key.java.ast.reference.ArrayReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the conversion rules of {@link TypeConverter} for primitive types.
 */
@SuppressWarnings("initialization.static.field.uninitialized")
class TypeConverterTest {
    @TempDir
    static Path directory;

    private static KeYEnvironment<?> environment;
    private static TypeConverter converter;

    @BeforeAll
    static void loadEnvironment() throws Exception {
        Path file = directory.resolve("A.java");
        Files.writeString(file, "public class A { }");
        environment = KeYEnvironment.load(file);
        converter = environment.getServices().getTypeConverter();
    }

    @AfterAll
    static void disposeEnvironment() {
        environment.dispose();
    }

    private static Expression intVariable() {
        var intType = Objects.requireNonNull(
            environment.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_INT), "int type");
        return new LocationVariable(new ProgramElementName("i"),
            Objects.requireNonNull(intType.getSort(), "int sort"));
    }

    private static Expression variable(String name, PrimitiveType type) {
        var keyJavaType =
            Objects.requireNonNull(environment.getJavaInfo().getKeYJavaType(type), "type " + type);
        return new LocationVariable(new ProgramElementName(name), new TypeRef(keyJavaType));
    }

    private static Type conditionalType(Expression thenExpr, Expression elseExpr) {
        var conditional = new Conditional(null, null, BooleanLiteral.TRUE, thenExpr, elseExpr);
        return Objects.requireNonNull(
            Objects.requireNonNull(
                conditional.getKeYJavaType(environment.getServices(), null), "conditional type")
                    .getJavaType(),
            "Java type of conditional");
    }

    private static Type promote(PrimitiveType left, PrimitiveType right) {
        JavaInfo javaInfo = environment.getJavaInfo();
        return Objects.requireNonNull(converter
                .getPromotedType(
                    Objects.requireNonNull(javaInfo.getKeYJavaType(left), "type " + left),
                    Objects.requireNonNull(javaInfo.getKeYJavaType(right), "type " + right))
                .getJavaType(),
            "promoted type");
    }

    @Test
    void intConstantNarrowsToTypeThatRepresentsIt() {
        assertTrue(converter.isImplicitNarrowing(new IntLiteral(5), PrimitiveType.JAVA_BYTE));
        assertTrue(converter.isImplicitNarrowing(new IntLiteral(-128), PrimitiveType.JAVA_BYTE));
        assertTrue(converter.isImplicitNarrowing(new IntLiteral(65535), PrimitiveType.JAVA_CHAR));
        assertTrue(converter.isImplicitNarrowing(new IntLiteral(-32768), PrimitiveType.JAVA_SHORT));
    }

    @Test
    void intConstantOutOfRangeDoesNotNarrow() {
        assertFalse(converter.isImplicitNarrowing(new IntLiteral(200), PrimitiveType.JAVA_BYTE));
        assertFalse(converter.isImplicitNarrowing(new IntLiteral(-1), PrimitiveType.JAVA_CHAR));
        assertFalse(
            converter.isImplicitNarrowing(new IntLiteral(40000), PrimitiveType.JAVA_SHORT));
    }

    @Test
    void charConstantNarrowsToTypeThatRepresentsIt() {
        assertTrue(converter.isImplicitNarrowing(new CharLiteral('a'), PrimitiveType.JAVA_BYTE));
        assertTrue(converter.isImplicitNarrowing(new CharLiteral('a'), PrimitiveType.JAVA_SHORT));
        assertFalse(
            converter.isImplicitNarrowing(new CharLiteral('ÿ'), PrimitiveType.JAVA_BYTE));
    }

    @Test
    void longConstantDoesNotNarrow() {
        assertFalse(converter.isImplicitNarrowing(new LongLiteral(5L), PrimitiveType.JAVA_BYTE));
    }

    @Test
    void nonConstantExpressionDoesNotNarrow() {
        assertFalse(converter.isImplicitNarrowing(intVariable(), PrimitiveType.JAVA_BYTE));
        assertFalse(converter.isImplicitNarrowing(intVariable(), PrimitiveType.JAVA_CHAR));
    }

    @Test
    void onlyByteShortAndCharAreNarrowingTargets() {
        assertFalse(converter.isImplicitNarrowing(new IntLiteral(5), PrimitiveType.JAVA_INT));
        assertFalse(converter.isImplicitNarrowing(new IntLiteral(5), PrimitiveType.JAVA_LONG));
    }

    @Test
    void binaryNumericPromotionOfJavaTypes() {
        assertEquals(PrimitiveType.JAVA_INT,
            promote(PrimitiveType.JAVA_BYTE, PrimitiveType.JAVA_CHAR));
        assertEquals(PrimitiveType.JAVA_LONG,
            promote(PrimitiveType.JAVA_INT, PrimitiveType.JAVA_LONG));
        assertEquals(PrimitiveType.JAVA_FLOAT,
            promote(PrimitiveType.JAVA_LONG, PrimitiveType.JAVA_FLOAT));
        assertEquals(PrimitiveType.JAVA_DOUBLE,
            promote(PrimitiveType.JAVA_DOUBLE, PrimitiveType.JAVA_FLOAT));
    }

    @Test
    void integerTypesPromoteToBigintOnBothSides() {
        assertEquals(PrimitiveType.JAVA_BIGINT,
            promote(PrimitiveType.JAVA_BIGINT, PrimitiveType.JAVA_INT));
        assertEquals(PrimitiveType.JAVA_BIGINT,
            promote(PrimitiveType.JAVA_INT, PrimitiveType.JAVA_BIGINT));
        assertEquals(PrimitiveType.JAVA_BIGINT,
            promote(PrimitiveType.JAVA_LONG, PrimitiveType.JAVA_BIGINT));
    }

    @Test
    void nonIntegerTypesDoNotPromoteToBigint() {
        assertThrows(RuntimeException.class,
            () -> promote(PrimitiveType.JAVA_BOOLEAN, PrimitiveType.JAVA_BIGINT));
        assertThrows(RuntimeException.class,
            () -> promote(PrimitiveType.JAVA_FLOAT, PrimitiveType.JAVA_BIGINT));
        assertThrows(RuntimeException.class,
            () -> promote(PrimitiveType.JAVA_DOUBLE, PrimitiveType.JAVA_BIGINT));
        assertThrows(RuntimeException.class,
            () -> promote(PrimitiveType.JAVA_BIGINT, PrimitiveType.JAVA_FLOAT));
    }

    @Test
    void conditionalWithFittingIntConstantHasTypeOfOtherOperand() {
        Expression b = variable("b", PrimitiveType.JAVA_BYTE);
        assertEquals(PrimitiveType.JAVA_BYTE, conditionalType(new IntLiteral(5), b));
        assertEquals(PrimitiveType.JAVA_BYTE, conditionalType(b, new IntLiteral(5)));
        assertEquals(PrimitiveType.JAVA_CHAR,
            conditionalType(new IntLiteral(98), new CharLiteral('a')));
    }

    @Test
    void conditionalWithIntConstantOutOfRangeIsPromoted() {
        Expression b = variable("b", PrimitiveType.JAVA_BYTE);
        assertEquals(PrimitiveType.JAVA_INT, conditionalType(new IntLiteral(200), b));
    }

    @Test
    void conditionalWithCharConstantAndByteIsPromoted() {
        // JLS 15.25 has no rule for a char constant, so binary numeric promotion applies.
        Expression b = variable("b", PrimitiveType.JAVA_BYTE);
        assertEquals(PrimitiveType.JAVA_INT, conditionalType(new CharLiteral('a'), b));
        assertEquals(PrimitiveType.JAVA_INT, conditionalType(b, new CharLiteral('a')));
    }

    @Test
    void conditionalOfVariablesIsPromoted() {
        Expression c = variable("c", PrimitiveType.JAVA_CHAR);
        Expression i = variable("i", PrimitiveType.JAVA_INT);
        assertEquals(PrimitiveType.JAVA_INT, conditionalType(c, i));
        assertEquals(PrimitiveType.JAVA_SHORT, conditionalType(
            variable("b", PrimitiveType.JAVA_BYTE), variable("s", PrimitiveType.JAVA_SHORT)));
    }

    @Test
    void arithmeticConditionalResolvesWithoutExecutionContext() {
        Expression sum = new BinaryOperator(BinaryOperatorKind.PLUS,
            variable("a", PrimitiveType.JAVA_INT), variable("b", PrimitiveType.JAVA_INT));
        assertEquals(PrimitiveType.JAVA_INT,
            conditionalType(sum, variable("c", PrimitiveType.JAVA_INT)));
    }

    @Test
    void unaryArithmeticResolvesWithoutExecutionContext() {
        Expression negative = new UnaryOperator(UnaryOperatorKind.NEGATIVE,
            variable("a", PrimitiveType.JAVA_INT));
        assertEquals(PrimitiveType.JAVA_INT,
            conditionalType(negative, variable("c", PrimitiveType.JAVA_INT)));
    }

    @Test
    void convertOperatorWithoutExecutionContext() {
        Expression equality = new BinaryOperator(BinaryOperatorKind.EQUALS,
            variable("a", PrimitiveType.JAVA_INT), variable("b", PrimitiveType.JAVA_INT));
        assertNotNull(converter.convertToLogicElement(equality));
    }

    @Test
    void convertLdtOperatorWithoutExecutionContext() {
        Expression sum = new BinaryOperator(BinaryOperatorKind.PLUS,
            variable("a", PrimitiveType.JAVA_FLOAT), variable("b", PrimitiveType.JAVA_FLOAT));
        assertNotNull(converter.convertToLogicElement(sum));
    }

    @Test
    void arrayReferenceResolvesBaseTypeWithoutExecutionContext() {
        var arrayType = Objects.requireNonNull(
            environment.getJavaInfo().getKeYJavaType("[I"), "array type");
        var arrayVariable = new LocationVariable(new ProgramElementName("arr"),
            new TypeRef(arrayType));
        var reference = new ArrayReference(arrayVariable, new Expression[] { new IntLiteral(0) });
        var result = Objects.requireNonNull(
            reference.getKeYJavaType(environment.getServices(), null), "array base type");
        assertEquals(PrimitiveType.JAVA_INT, result.getJavaType());
    }
}
