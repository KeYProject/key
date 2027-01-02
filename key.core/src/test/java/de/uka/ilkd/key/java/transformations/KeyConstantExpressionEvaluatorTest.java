/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;

import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ParenthesizedExpression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.CharLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.DoubleLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.FloatLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.IntLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.LongLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.NullLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.StringLiteral;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperatorKind;
import de.uka.ilkd.key.java.ast.expression.operator.Conditional;
import de.uka.ilkd.key.java.ast.expression.operator.TypeCast;
import de.uka.ilkd.key.java.ast.expression.operator.UnaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.UnaryOperatorKind;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramConstant;

import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests constant expression evaluation on KeY's Java AST.
 */
class KeyConstantExpressionEvaluatorTest {
    @TempDir
    static Path directory;

    private static KeYEnvironment<?> environment;
    private static JavaInfo javaInfo;

    @BeforeAll
    static void loadEnvironment() throws Exception {
        Path file = directory.resolve("A.java");
        Files.writeString(file, "public class A { }");
        environment = KeYEnvironment.load(file);
        javaInfo = environment.getJavaInfo();
    }

    @AfterAll
    static void disposeEnvironment() {
        environment.dispose();
    }

    private static TypeRef typeRef(PrimitiveType type) {
        return new TypeRef(javaInfo.getKeYJavaType(type));
    }

    private static Expression cast(PrimitiveType type, Expression expression) {
        return new TypeCast(expression, typeRef(type));
    }

    private static Expression intLiteral(int value) {
        return new IntLiteral(value);
    }

    private static Expression binary(BinaryOperatorKind kind, Expression left, Expression right) {
        return new BinaryOperator(kind, left, right);
    }

    private static Expression unary(UnaryOperatorKind kind, Expression operand) {
        return new UnaryOperator(kind, operand);
    }

    private static Object evaluate(Expression expression) {
        return new ConstantExpressionEvaluator().valueOf(expression).orElseThrow();
    }

    private static void assertNotConstant(Expression expression) {
        assertTrue(new ConstantExpressionEvaluator().valueOf(expression).isEmpty(),
            () -> "expected non-constant: " + expression);
    }

    private static Expression initializer(KeYEnvironment<?> env, String className,
            String methodName, int statement) {
        JavaInfo info = env.getJavaInfo();
        var classType = info.getKeYJavaType(className);
        IProgramMethod method = info.getAllProgramMethods(classType).stream()
                .filter(candidate -> candidate.getMethodDeclaration().getName().equals(methodName))
                .findFirst().orElseThrow();
        LocalVariableDeclaration declaration = (LocalVariableDeclaration) method
                .getMethodDeclaration().getBody().getStatementAt(statement);
        return declaration.getVariables().get(0).getInitializer();
    }

    @Test
    void castsBetweenPrimitiveTypes() {
        assertEquals((byte) 200, evaluate(cast(PrimitiveType.JAVA_BYTE, intLiteral(200))));
        assertEquals((short) 40000, evaluate(cast(PrimitiveType.JAVA_SHORT, intLiteral(40000))));
        assertEquals('A', evaluate(cast(PrimitiveType.JAVA_CHAR, intLiteral(65))));
        assertEquals(3, evaluate(cast(PrimitiveType.JAVA_INT, new DoubleLiteral("3.9d"))));
        assertEquals(97, evaluate(cast(PrimitiveType.JAVA_INT, new CharLiteral('a'))));
        assertEquals(1, evaluate(cast(PrimitiveType.JAVA_INT, new LongLiteral(1L))));
        assertEquals(5L, evaluate(cast(PrimitiveType.JAVA_LONG, intLiteral(5))));
        assertEquals(1.0f, evaluate(cast(PrimitiveType.JAVA_FLOAT, intLiteral(1))));
        assertEquals(1.5d,
            evaluate(cast(PrimitiveType.JAVA_DOUBLE, new FloatLiteral("1.5f"))));
        assertEquals(true, evaluate(cast(PrimitiveType.JAVA_BOOLEAN, BooleanLiteral.TRUE)));
        assertEquals((byte) 44, evaluate(cast(PrimitiveType.JAVA_BYTE, new LongLiteral(300L))));

        TypeRef stringType = new TypeRef(javaInfo.getKeYJavaType("java.lang.String"));
        assertEquals("a",
            evaluate(new TypeCast(new StringLiteral("\"a\""), stringType)));
    }

    @Test
    void arithmeticBitwiseShiftAndUnaryOperators() {
        assertEquals(3, evaluate(binary(BinaryOperatorKind.DIVIDE, intLiteral(7), intLiteral(2))));
        assertEquals(1,
            evaluate(binary(BinaryOperatorKind.MODULO, intLiteral(7), intLiteral(2))));
        assertEquals(7, evaluate(binary(BinaryOperatorKind.PLUS,
            binary(BinaryOperatorKind.TIMES, intLiteral(2), intLiteral(3)), intLiteral(1))));
        assertEquals(2,
            evaluate(binary(BinaryOperatorKind.SHIFT_LEFT, intLiteral(1), intLiteral(33))));
        assertEquals(15, evaluate(binary(BinaryOperatorKind.UNSIGNED_SHIFT_RIGHT,
            unary(UnaryOperatorKind.NEGATIVE, intLiteral(8)), intLiteral(28))));
        assertEquals(4,
            evaluate(binary(BinaryOperatorKind.SHIFT_RIGHT, intLiteral(8), intLiteral(1))));
        assertEquals(~5 & 12 | 1 ^ 2, evaluate(binary(BinaryOperatorKind.BINARY_OR,
            binary(BinaryOperatorKind.BINARY_AND,
                unary(UnaryOperatorKind.BINARY_NOT, intLiteral(5)), intLiteral(12)),
            binary(BinaryOperatorKind.BINARY_XOR, intLiteral(1), intLiteral(2)))));
        assertEquals(1L << 40, evaluate(binary(BinaryOperatorKind.SHIFT_LEFT,
            new LongLiteral(1L), intLiteral(40))));
        assertEquals(3.0f, evaluate(binary(BinaryOperatorKind.TIMES,
            new FloatLiteral("1.5f"), intLiteral(2))));
        assertEquals(4.0d, evaluate(binary(BinaryOperatorKind.PLUS,
            new DoubleLiteral("1.5d"), new DoubleLiteral("2.5d"))));
        assertEquals(5, evaluate(unary(UnaryOperatorKind.POSITIVE, intLiteral(5))));
        assertEquals(-5, evaluate(unary(UnaryOperatorKind.NEGATIVE, intLiteral(5))));
        assertEquals(~5, evaluate(unary(UnaryOperatorKind.BINARY_NOT, intLiteral(5))));
        assertEquals(5, evaluate(new ParenthesizedExpression(intLiteral(5))));
    }

    @Test
    void comparisonAndBooleanOperators() {
        assertEquals(false,
            evaluate(binary(BinaryOperatorKind.LESS_THAN, intLiteral(5), intLiteral(3))));
        assertEquals(true, evaluate(binary(BinaryOperatorKind.LESS_OR_EQUALS,
            intLiteral(3), intLiteral(3))));
        assertEquals(true,
            evaluate(binary(BinaryOperatorKind.GREATER_THAN, intLiteral(3), intLiteral(2))));
        assertEquals(false, evaluate(binary(BinaryOperatorKind.GREATER_OR_EQUALS,
            intLiteral(2), intLiteral(3))));
        assertEquals(true,
            evaluate(binary(BinaryOperatorKind.EQUALS, intLiteral(2), intLiteral(2))));
        assertEquals(false,
            evaluate(binary(BinaryOperatorKind.NOT_EQUALS, intLiteral(2), intLiteral(2))));
        assertEquals(true,
            evaluate(binary(BinaryOperatorKind.LESS_THAN, new DoubleLiteral("1.0d"),
                new DoubleLiteral("2.0d"))));

        assertEquals(false, evaluate(binary(BinaryOperatorKind.LOGICAL_AND,
            BooleanLiteral.TRUE, BooleanLiteral.FALSE)));
        assertEquals(true, evaluate(binary(BinaryOperatorKind.LOGICAL_OR,
            BooleanLiteral.TRUE, BooleanLiteral.FALSE)));
        assertEquals(false, evaluate(binary(BinaryOperatorKind.BINARY_AND,
            BooleanLiteral.TRUE, BooleanLiteral.FALSE)));
        assertEquals(true, evaluate(binary(BinaryOperatorKind.BINARY_OR,
            BooleanLiteral.TRUE, BooleanLiteral.FALSE)));
        assertEquals(false, evaluate(binary(BinaryOperatorKind.BINARY_XOR,
            BooleanLiteral.TRUE, BooleanLiteral.TRUE)));
        assertEquals(false, evaluate(binary(BinaryOperatorKind.EQUALS,
            BooleanLiteral.TRUE, BooleanLiteral.FALSE)));
        assertEquals(true, evaluate(binary(BinaryOperatorKind.NOT_EQUALS,
            BooleanLiteral.TRUE, BooleanLiteral.FALSE)));
        assertEquals(false,
            evaluate(unary(UnaryOperatorKind.LOGICAL_NOT, BooleanLiteral.TRUE)));
    }

    @Test
    void stringConcatenation() {
        assertEquals("a1",
            evaluate(binary(BinaryOperatorKind.PLUS, new StringLiteral("\"a\""),
                intLiteral(1))));
        assertEquals("btrue",
            evaluate(binary(BinaryOperatorKind.PLUS, new CharLiteral('b'),
                new StringLiteral("\"true\""))));
        assertEquals("x=5", evaluate(binary(BinaryOperatorKind.PLUS,
            new StringLiteral("\"x=\""), intLiteral(5))));
        assertEquals(true, evaluate(binary(BinaryOperatorKind.EQUALS,
            new StringLiteral("\"a\""), new StringLiteral("\"a\""))));
        assertEquals(true, evaluate(binary(BinaryOperatorKind.NOT_EQUALS,
            new StringLiteral("\"a\""), new StringLiteral("\"b\""))));
    }

    @Test
    void conditionals() {
        assertEquals(1, evaluate(new Conditional(null, null, BooleanLiteral.TRUE,
            intLiteral(1), intLiteral(2))));
        assertEquals(2, evaluate(new Conditional(null, null, BooleanLiteral.FALSE,
            intLiteral(1), intLiteral(2))));
        assertEquals((short) 2,
            evaluate(new Conditional(null, null, BooleanLiteral.FALSE,
                cast(PrimitiveType.JAVA_BYTE, intLiteral(1)),
                cast(PrimitiveType.JAVA_SHORT, intLiteral(2)))));
        assertEquals('b', evaluate(new Conditional(null, null, BooleanLiteral.FALSE,
            new CharLiteral('a'), intLiteral(98))));
        assertEquals(1L, evaluate(new Conditional(null, null, BooleanLiteral.TRUE,
            intLiteral(1), new LongLiteral(2L))));
    }

    @Test
    void constantVariables() {
        TypeRef intType = typeRef(PrimitiveType.JAVA_INT);
        LocationVariable local = new LocationVariable(new ProgramElementName("K"), intType,
            false, true, new IntLiteral(5));
        assertEquals(5, evaluate(local));
        assertEquals(6, evaluate(binary(BinaryOperatorKind.PLUS, local, intLiteral(1))));

        var objectType = javaInfo.getKeYJavaType("java.lang.Object");
        ProgramConstant field = new ProgramConstant(new ProgramElementName("FIELD_K"), intType,
            objectType, true, new IntLiteral(7));
        assertEquals(7, evaluate(field));
        FieldReference reference = new FieldReference(field, new TypeRef(objectType));
        assertEquals(7, evaluate(reference));
    }

    @Test
    void fieldReferencesRequireSimpleOrTypeQualifiedConstantVariable() {
        var objectType = javaInfo.getKeYJavaType("java.lang.Object");
        LocationVariable instanceConstant = new LocationVariable(new ProgramElementName("I"),
            typeRef(PrimitiveType.JAVA_INT), objectType, false, false, false, true,
            new IntLiteral(1));
        assertEquals(1, evaluate(new FieldReference(instanceConstant, null)));
        assertNotConstant(new FieldReference(instanceConstant, new ThisReference()));
        assertNotConstant(new FieldReference(instanceConstant,
            new LocationVariable(new ProgramElementName("other"),
                typeRef(PrimitiveType.JAVA_INT))));
        MethodReference call = new MethodReference(ImmutableList.<Expression>nil(),
            new ProgramElementName("getObj"), new ThisReference());
        assertNotConstant(new FieldReference(instanceConstant, call));
        assertNotConstant(new FieldReference(instanceConstant, new TypeRef(objectType)));

        ProgramConstant staticConstant = new ProgramConstant(new ProgramElementName("S"),
            typeRef(PrimitiveType.JAVA_INT), objectType, true, new IntLiteral(2));
        assertEquals(2, evaluate(new FieldReference(staticConstant, null)));
        assertEquals(2, evaluate(new FieldReference(staticConstant, new TypeRef(objectType))));
        assertNotConstant(new FieldReference(staticConstant, new ThisReference()));
    }

    @Test
    void parsedFieldReferencesDistinguishSimpleNamesFromInstanceReceivers(@TempDir Path sourceDir)
            throws Exception {
        Path file = sourceDir.resolve("Fields.java");
        Files.writeString(file, """
                public class Fields {
                    final int I = 1;
                    static final int S = 2;
                    final Fields other = null;
                    Fields getObj() {
                        return this;
                    }
                    void m() {
                        int simple = I;
                        int staticSimple = S;
                        int typeQualified = Fields.S;
                        int explicitThis = this.I;
                        int receiver = other.I;
                        int call = getObj().I;
                    }
                }
                """);
        KeYEnvironment<?> fieldsEnvironment = KeYEnvironment.load(file);
        try {
            assertEquals(1, evaluate(initializer(fieldsEnvironment, "Fields", "m", 0)));
            assertEquals(2, evaluate(initializer(fieldsEnvironment, "Fields", "m", 1)));
            assertEquals(2, evaluate(initializer(fieldsEnvironment, "Fields", "m", 2)));
            assertNotConstant(initializer(fieldsEnvironment, "Fields", "m", 3));
            assertNotConstant(initializer(fieldsEnvironment, "Fields", "m", 4));
            assertNotConstant(initializer(fieldsEnvironment, "Fields", "m", 5));
        } finally {
            fieldsEnvironment.dispose();
        }
    }

    @Test
    void nonConstantAndInvalidExpressions() {
        LocationVariable variable = new LocationVariable(new ProgramElementName("x"),
            typeRef(PrimitiveType.JAVA_INT));
        assertNotConstant(variable);
        assertNotConstant(NullLiteral.NULL);
        assertNotConstant(binary(BinaryOperatorKind.DIVIDE, intLiteral(1), intLiteral(0)));
        assertNotConstant(binary(BinaryOperatorKind.MODULO, intLiteral(1), intLiteral(0)));
        assertNotConstant(
            new Conditional(null, null, BooleanLiteral.TRUE, intLiteral(1), variable));
        assertNotConstant(binary(BinaryOperatorKind.LOGICAL_AND, intLiteral(1), intLiteral(2)));
        assertNotConstant(binary(BinaryOperatorKind.PLUS, BooleanLiteral.TRUE, intLiteral(1)));
    }
}
