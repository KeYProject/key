/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedList;
import java.util.Queue;
import java.util.Set;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.key.KeyEscapeExpression;
import com.github.javaparser.ast.key.KeyPassiveExpression;
import com.github.javaparser.ast.key.sv.KeyExpressionSV;
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.ast.visitor.GenericVisitorAdapter;
import com.github.javaparser.resolution.types.ResolvedType;
import org.jspecify.annotations.Nullable;

/**
 * An evaluator for constant expression in Java.
 *
 * @author Alexander Weigl
 * @version 1 (11/2/21)
 */
public class ConstantExpressionEvaluator {
    public boolean isCompileTimeConstant(Expression expr) throws EvaluationException {
        var ccev = new ConstantExpressionEvaluatorVisitor();
        try {
            expr.accept(ccev, null);
            return true;
        } catch (RuntimeException e) {
            return false;
        }
    }

    public Expression evaluate(Expression expression) throws EvaluationException {
        var ccev = new ConstantExpressionEvaluatorVisitor();
        try {
            Object value = expression.accept(ccev, null);
            return toLiteral(value);
        } catch (RuntimeException e) {
            throw new EvaluationException("", e);
        }
    }

    private Expression toLiteral(Object value) throws EvaluationException {
        if (value instanceof Boolean) {
            return new BooleanLiteralExpr((Boolean) value);
        }
        if (value instanceof String) {
            return new StringLiteralExpr(value.toString());
        }
        if (value instanceof Integer) {
            return new IntegerLiteralExpr(value.toString());
        }
        if (value instanceof Float) {
            return new DoubleLiteralExpr(value + "f");
        }
        if (value instanceof Double) {
            return new DoubleLiteralExpr(value + "D");
        }
        if (value instanceof Short) {
            return new IntegerLiteralExpr(value.toString());
        }
        if (value instanceof Long) {
            return new IntegerLiteralExpr(value + "L");
        }
        if (value instanceof Byte) {
            return new IntegerLiteralExpr(value.toString());
        }
        if (value instanceof Character) {
            return new CharLiteralExpr(value.toString());
        }
        throw new EvaluationException("Can not express the given value as a literal", null);
    }

    public Expression evaluate(String string) throws EvaluationException {
        return evaluate(StaticJavaParser.parseExpression(string));
    }

    private static class ConstantExpressionEvaluatorVisitor
            extends GenericVisitorAdapter<Object, Void> {

        /**
         * Marker for the Java {@code null} literal. It is a constant that stringifies
         * to {@code "null"}, unlike the evaluator's {@code null} return value, which
         * signals that an expression is not a compile-time constant.
         */
        private static final Object NULL_VALUE = new Object();

        private final Queue<FieldDeclaration> path = new LinkedList<>();

        /** Guards against a constant-variable initializer that refers to itself. */
        private final Set<Node> constantPath =
            Collections.newSetFromMap(new IdentityHashMap<>());

        @Override
        public Object visit(ArrayAccessExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(ArrayCreationExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(ArrayInitializerExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(AssignExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(BinaryExpr n, Void arg) {
            Object left = n.getLeft().accept(this, arg);
            Object right = n.getRight().accept(this, arg);
            // A char operand promotes to int (JLS 5.6.2); a constant variable of char type now
            // yields a Character, so fold it like the int it becomes. String concatenation
            // keeps the char operand, since it is rendered from its own type (JLS 15.18.1).
            if ((left instanceof Character || right instanceof Character)
                    && !(left instanceof String || right instanceof String)) {
                left = toIntOperand(left);
                right = toIntOperand(right);
            }
            int[] operands = intOperands(left, right);
            boolean hasInts = operands != null;
            return switch (n.getOperator()) {
                case IMPLICATION, ANTIVALENCE, EQUIVALENCE, RIMPLICATION, SUB_LOCKE, SUB_LOCK,
                        RANGE, SUBTYPE ->
                    throw new RuntimeException();
                case OR -> {
                    if (left instanceof Boolean && right instanceof Boolean)
                        yield ((Boolean) left) || (Boolean) right;
                    throw new RuntimeException();
                }
                case AND -> {
                    if (left instanceof Boolean && right instanceof Boolean)
                        yield ((Boolean) left) && (Boolean) right;
                    throw new RuntimeException();
                }
                case BINARY_OR -> {
                    if (hasInts)
                        yield operands[0] | operands[1];
                    throw new RuntimeException();
                }
                case BINARY_AND -> {
                    if (hasInts)
                        yield operands[0] & operands[1];
                    throw new RuntimeException();
                }
                case XOR -> {
                    if (hasInts)
                        yield operands[0] ^ operands[1];
                    throw new RuntimeException();
                }
                case EQUALS -> equalValues(left, right);
                case NOT_EQUALS -> !equalValues(left, right);
                case LESS -> {
                    if (hasInts)
                        yield operands[0] < operands[1];
                    throw new RuntimeException();
                }
                case GREATER -> {
                    if (hasInts)
                        yield operands[0] > operands[1];
                    throw new RuntimeException();
                }
                case LESS_EQUALS -> {
                    if (hasInts)
                        yield operands[0] <= operands[1];
                    throw new RuntimeException();
                }
                case GREATER_EQUALS -> {
                    if (hasInts)
                        yield operands[0] >= operands[1];
                    throw new RuntimeException();
                }
                case LEFT_SHIFT -> {
                    if (hasInts)
                        yield operands[0] << operands[1];
                    throw new RuntimeException();
                }
                case SIGNED_RIGHT_SHIFT -> {
                    if (hasInts)
                        yield operands[0] >> operands[1];
                    throw new RuntimeException();
                }
                case UNSIGNED_RIGHT_SHIFT -> {
                    if (hasInts)
                        yield operands[0] >>> operands[1];
                    throw new RuntimeException();
                }
                case PLUS -> {
                    if (left instanceof String || right instanceof String) {
                        yield concatenate(left, right);
                    }
                    if (hasInts)
                        yield operands[0] + operands[1];
                    throw new RuntimeException();
                }
                case MINUS -> {
                    if (hasInts)
                        yield operands[0] - operands[1];
                    throw new RuntimeException();
                }
                case MULTIPLY -> {
                    if (hasInts)
                        yield operands[0] * operands[1];
                    throw new RuntimeException();
                }
                case DIVIDE -> {
                    if (hasInts)
                        yield operands[0] / operands[1];
                    throw new RuntimeException();
                }
                case REMAINDER -> {
                    if (hasInts)
                        yield operands[0] % operands[1];
                    throw new RuntimeException();
                }
            };
        }

        /** Folds two operands that are both integral ({@code int}-like) to a pair of ints. */
        private static @Nullable int[] intOperands(Object left, Object right) {
            if (isIntOperand(left) && isIntOperand(right)) {
                return new int[] { toIntOperand(left), toIntOperand(right) };
            }
            return null;
        }

        private static boolean isIntOperand(Object value) {
            return value instanceof Character || value instanceof Integer
                    || value instanceof Short || value instanceof Byte;
        }

        private static int toIntOperand(Object value) {
            if (value instanceof Character character) {
                return character;
            }
            if (value instanceof Number number) {
                return number.intValue();
            }
            return notRepresentable(value);
        }

        /** Compares two constant values under binary numeric promotion (JLS 5.6.2). */
        private static boolean equalValues(Object left, Object right) {
            if (left == null || right == null) {
                // an operand that is not a compile-time constant cannot be folded
                throw new RuntimeException();
            }
            if (isNumeric(left) != isNumeric(right)) {
                throw new RuntimeException();
            }
            if (isNumeric(left)) {
                if (isIntOperand(left) && isIntOperand(right)) {
                    return toIntOperand(left) == toIntOperand(right);
                }
                return toDoubleOperand(left) == toDoubleOperand(right);
            }
            return left.equals(right);
        }

        private static boolean isNumeric(Object value) {
            return value instanceof Number || value instanceof Character;
        }

        private static double toDoubleOperand(Object value) {
            if (value instanceof Character character) {
                return character;
            }
            if (value instanceof Number number) {
                return number.doubleValue();
            }
            return notRepresentable(value);
        }

        /** String concatenation of two constant values (JLS 15.18.1). */
        private static String concatenate(Object left, Object right) {
            if (left == null || right == null) {
                // one side is not a compile-time constant: the concatenation is not either
                // (JLS 15.29) and must not fold to a literal
                throw new RuntimeException("operand is not a compile-time constant");
            }
            return stringValue(left) + stringValue(right);
        }

        /** Converts a constant value to a String under string conversion (JLS 5.1.11). */
        private static String stringValue(Object value) {
            if (value == NULL_VALUE) {
                return "null";
            }
            if (value instanceof String string) {
                return string;
            }
            if (value instanceof Character character) {
                return String.valueOf(character);
            }
            if (value instanceof Boolean aBoolean) {
                return aBoolean.toString();
            }
            if (value instanceof Number number) {
                return number.toString();
            }
            throw new RuntimeException(
                "cannot concatenate the constant value " + value);
        }

        @Override
        public Object visit(BooleanLiteralExpr n, Void arg) {
            return n.getValue();
        }

        @Override
        public Object visit(CastExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(CharLiteralExpr n, Void arg) {
            return n.getValue().charAt(0);
        }

        @Override
        public Object visit(ClassExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(ConditionalExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(DoubleLiteralExpr n, Void arg) {
            return n.asDouble();
        }

        @Override
        public Object visit(EnclosedExpr n, Void arg) {
            return n.getInner().accept(this, arg);
        }

        @Override
        public Object visit(ExplicitConstructorInvocationStmt n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(FieldAccessExpr n, Void arg) {
            final FieldDeclaration fd =
                (FieldDeclaration) n.resolve().asField().toAst().orElse(null);
            if (fd.isFinal() && fd.isStatic() && !path.contains(fd)) {
                path.add(fd);
                var result = super.visit(fd, arg);
                path.remove(fd);
                Object converted = convertToDeclaredType(result,
                    fd.getVariables().getFirst().getType().resolve());
                return converted;
            } else {
                return null;
            }
        }

        @Override
        public Object visit(InstanceOfExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(IntegerLiteralExpr n, Void arg) {
            return n.asNumber();
        }

        @Override
        public Object visit(LambdaExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(LongLiteralExpr n, Void arg) {
            return n.asNumber();
        }

        @Override
        public Object visit(MarkerAnnotationExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(MethodCallExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(MethodReferenceExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(NameExpr n, Void arg) {
            try {
                var ast = n.resolve().toAst().orElse(null);
                VariableDeclarator declarator = declarationOf(ast, n.getNameAsString());
                if (declarator != null && isConstantVariable(declarator)) {
                    if (!constantPath.add(declarator)) {
                        return null;
                    }
                    try {
                        return declarator.getInitializer()
                                .map(initializer -> convertToDeclaredType(
                                    initializer.accept(this, arg),
                                    declarator.getType().resolve()))
                                .orElse(null);
                    } finally {
                        constantPath.remove(declarator);
                    }
                }
            } catch (RuntimeException e) {
                // Not resolvable (or not a constant variable): not a compile-time constant.
            }
            return super.visit(n, arg);
        }

        /** Resolves the declarator that {@code toAst()} represents for a variable reference. */
        private static @Nullable VariableDeclarator declarationOf(@Nullable Object ast,
                String name) {
            if (ast instanceof VariableDeclarator declarator) {
                return declarator;
            }
            if (ast instanceof VariableDeclarationExpr declaration) {
                return declaration.getVariables().stream()
                        .filter(variable -> variable.getNameAsString().equals(name))
                        .findFirst()
                        .orElse(null);
            }
            if (ast instanceof FieldDeclaration field) {
                return field.getVariables().stream()
                        .filter(variable -> variable.getNameAsString().equals(name))
                        .findFirst()
                        .orElse(null);
            }
            return null;
        }

        /**
         * A constant variable is final and of a primitive type or {@code String} (JLS 4.12.4).
         */
        private static boolean isConstantVariable(VariableDeclarator declarator) {
            var parent = declarator.getParentNode().orElse(null);
            boolean isFinal;
            if (parent instanceof FieldDeclaration field) {
                isFinal = field.isFinal();
            } else if (parent instanceof VariableDeclarationExpr declaration) {
                isFinal = declaration.getModifiers().stream()
                        .anyMatch(
                            modifier -> modifier.getKeyword() == Modifier.DefaultKeyword.FINAL);
            } else {
                return false;
            }
            if (!isFinal) {
                return false;
            }
            try {
                var type = declarator.getType().resolve();
                return type.isPrimitive() || (type.isReferenceType()
                        && "java.lang.String".equals(type.asReferenceType().getQualifiedName()));
            } catch (RuntimeException e) {
                return false;
            }
        }

        /**
         * The value of a constant variable is its constant initializer converted to the declared
         * type of the variable (JLS 4.12.4). Folding {@code final char C = 97} must yield a char
         * {@code 'a'} and {@code final int K = 'a'} an int {@code 97}, because the declared type
         * decides how the constant is used (string concatenation, method dispatch, narrowing).
         */
        private static Object convertToDeclaredType(Object value, ResolvedType declared) {
            if (value == null || !declared.isPrimitive()) {
                return value;
            }
            return switch (declared.asPrimitive().describe()) {
                case "boolean" -> value instanceof Boolean aBoolean ? aBoolean
                        : notRepresentable(value);
                case "byte" -> Byte.valueOf((byte) asInt(value));
                case "char" -> Character.valueOf((char) asInt(value));
                case "short" -> Short.valueOf((short) asInt(value));
                case "int" -> Integer.valueOf(asInt(value));
                case "long" -> Long.valueOf(asLong(value));
                case "float" -> Float.valueOf(asFloat(value));
                case "double" -> Double.valueOf(asDouble(value));
                default -> value;
            };
        }

        private static int asInt(Object value) {
            if (value instanceof Number number) {
                return number.intValue();
            }
            if (value instanceof Character character) {
                return character;
            }
            return notRepresentable(value);
        }

        private static long asLong(Object value) {
            if (value instanceof Number number) {
                return number.longValue();
            }
            if (value instanceof Character character) {
                return character;
            }
            return notRepresentable(value);
        }

        private static float asFloat(Object value) {
            if (value instanceof Number number) {
                return number.floatValue();
            }
            return notRepresentable(value);
        }

        private static double asDouble(Object value) {
            if (value instanceof Number number) {
                return number.doubleValue();
            }
            return notRepresentable(value);
        }

        private static <T> T notRepresentable(Object value) {
            throw new RuntimeException(
                "value " + value + " is not representable as the declared constant type");
        }

        @Override
        public Object visit(NormalAnnotationExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(NullLiteralExpr n, Void arg) {
            return NULL_VALUE;
        }

        @Override
        public Object visit(ObjectCreationExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(SingleMemberAnnotationExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(StringLiteralExpr n, Void arg) {
            return n.asString();
        }

        @Override
        public Object visit(SuperExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(ThisExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(TypeExpr n, Void arg) {
            return super.visit(n, arg);
        }

        @Override
        public Object visit(UnaryExpr n, Void arg) {
            Object value = n.getExpression().accept(this, arg);
            // A char operand promotes to int (JLS 5.6.1); a constant variable of char type now
            // yields a Character, so fold it like the int it becomes.
            if (value instanceof Character character) {
                value = (int) character;
            }
            switch (n.getOperator()) {
                case PLUS:
                    return value;
                case MINUS:
                    if (value instanceof Integer)
                        return -(Integer) value;
                    if (value instanceof Long)
                        return -(Long) value;
                    if (value instanceof Byte)
                        return -(Byte) value;
                    if (value instanceof Short)
                        return -(Short) value;
                    if (value instanceof Double)
                        return -(Double) value;
                    if (value instanceof Float)
                        return -(Float) value;
                    throw new RuntimeException();
                case PREFIX_INCREMENT:
                case POSTFIX_INCREMENT:
                    if (value instanceof Integer)
                        return 1 + (Integer) value;
                    if (value instanceof Long)
                        return 1 + (Long) value;
                    if (value instanceof Byte)
                        return 1 + (Byte) value;
                    if (value instanceof Short)
                        return 1 + (Short) value;
                    if (value instanceof Double)
                        return 1 + (Double) value;
                    if (value instanceof Float)
                        return 1 + (Float) value;
                    throw new RuntimeException();
                case PREFIX_DECREMENT:
                case POSTFIX_DECREMENT:
                    if (value instanceof Integer)
                        return ((Integer) value) - 1;
                    if (value instanceof Long)
                        return ((Long) value) - 1;
                    if (value instanceof Byte)
                        return ((Byte) value) - 1;
                    if (value instanceof Short)
                        return ((Short) value) - 1;
                    if (value instanceof Double)
                        return ((Double) value) - 1;
                    if (value instanceof Float)
                        return ((Float) value) - 1;
                    throw new RuntimeException();
                case LOGICAL_COMPLEMENT:
                    if (value instanceof Boolean)
                        return !(Boolean) value;
                    throw new RuntimeException();
                case BITWISE_COMPLEMENT:
                    if (value instanceof Integer)
                        return ~((Integer) value);
                    if (value instanceof Long)
                        return ~((Long) value);
                    if (value instanceof Byte)
                        return ~((Byte) value);
                    if (value instanceof Short)
                        return ~((Short) value);
            }
            throw new RuntimeException("unsupported expression");
        }

        @Override
        public Object visit(VariableDeclarationExpr n, Void arg) {
            throw new RuntimeException("unsupported expression");
        }

        @Override
        public Object visit(SwitchExpr n, Void arg) {
            throw new RuntimeException("unsupported expression");
        }

        @Override
        public Object visit(TextBlockLiteralExpr n, Void arg) {
            return n.asString();
        }

        @Override
        public Object visit(RecordPatternExpr n, Void arg) {
            throw new RuntimeException("unsupported expression");
        }

        @Override
        public Object visit(TypePatternExpr n, Void arg) {
            throw new RuntimeException("unsupported expression");
        }

        @Override
        public Object visit(KeyEscapeExpression n, Void arg) {
            throw new RuntimeException("unsupported expression");

        }

        @Override
        public Object visit(KeyExpressionSV n, Void arg) {
            throw new RuntimeException("unsupported expression");

        }

        @Override
        public Object visit(KeyPassiveExpression n, Void arg) {
            throw new RuntimeException("unsupported expression");

        }
    }
}
