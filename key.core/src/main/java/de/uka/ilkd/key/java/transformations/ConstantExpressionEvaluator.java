/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.Optional;

import de.uka.ilkd.key.java.ast.expression.ParenthesizedExpression;
import de.uka.ilkd.key.java.ast.expression.literal.*;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperatorKind;
import de.uka.ilkd.key.java.ast.expression.operator.Conditional;
import de.uka.ilkd.key.java.ast.expression.operator.TypeCast;
import de.uka.ilkd.key.java.ast.expression.operator.UnaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.UnaryOperatorKind;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.Modifier.DefaultKeyword;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.nodeTypes.NodeWithVariables;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.ast.visitor.GenericVisitorWithDefaults;
import com.github.javaparser.resolution.declarations.ResolvedValueDeclaration;

/**
 * An evaluator for constant expressions (JLS 15.29) and constant variables (JLS 4.12.4). The value
 * of a constant expression is an instance of {@link String} or of the wrapper class of its
 * primitive type. It is computed as in Java.
 *
 * @author Alexander Weigl
 * @version 1 (11/2/21)
 */
public class ConstantExpressionEvaluator {

    /**
     * Returns whether an expression is a constant expression.
     *
     * @param expr the expression
     * @return true if {@code expr} is a constant expression
     */
    public boolean isCompileTimeConstant(Expression expr) {
        return valueOf(expr).isPresent();
    }

    /**
     * Returns the value of a constant expression as a literal. A negative number is represented
     * by a literal with a minus sign.
     *
     * @param expression the expression
     * @return the literal
     * @throws EvaluationException if {@code expression} is not a constant expression
     */
    public Expression evaluate(Expression expression) throws EvaluationException {
        final Object value = valueOf(expression).orElseThrow(
            () -> new EvaluationException("Not a constant expression: " + expression, null));
        return toLiteral(value);
    }

    public Expression evaluate(String string) throws EvaluationException {
        return evaluate(StaticJavaParser.parseExpression(string));
    }

    /**
     * Returns the value of a constant variable. Its type is primitive or {@code String} and its
     * initializer is a constant expression. The value is converted to the type of the variable.
     *
     * @param variable the declarator of a final variable
     * @return the value, or empty if the variable is not a constant variable
     */
    public Optional<Object> valueOf(VariableDeclarator variable) {
        try {
            return Optional.of(new ConstantExpressionEvaluatorVisitor().evaluate(variable));
        } catch (RuntimeException e) {
            return Optional.empty();
        }
    }

    private Optional<Object> valueOf(Expression expr) {
        try {
            return Optional.of(expr.accept(new ConstantExpressionEvaluatorVisitor(), null));
        } catch (RuntimeException e) {
            return Optional.empty();
        }
    }

    /**
     * Returns the value of a constant expression in KeY's Java AST, including references to
     * constant variables whose literal value is known. The value is an instance of {@link String}
     * or of the wrapper class of its primitive type.
     *
     * @param expression the KeY Java AST expression
     * @return the value, or empty if the expression is not a constant expression
     */
    public Optional<Object> valueOf(
            de.uka.ilkd.key.java.ast.expression.Expression expression) {
        try {
            return Optional.of(new KeyExpressionEvaluator().evaluate(expression));
        } catch (RuntimeException e) {
            return Optional.empty();
        }
    }

    private static Expression toLiteral(Object value) {
        return switch (value) {
            case String s -> new StringLiteralExpr().setString(s);
            case Boolean b -> new BooleanLiteralExpr(b);
            case Character c -> new CharLiteralExpr(c);
            case Long l -> new LongLiteralExpr(l + "L");
            case Float f -> new DoubleLiteralExpr(f + "f");
            case Double d -> new DoubleLiteralExpr(d + "D");
            default -> new IntegerLiteralExpr(value.toString());
        };
    }

    /**
     * Computes the value of a constant expression. The kinds of expressions without a visit method
     * are not constant.
     */
    private static class ConstantExpressionEvaluatorVisitor
            extends GenericVisitorWithDefaults<Object, Void> {

        /** The variables whose initializers are being evaluated. */
        private final Deque<VariableDeclarator> path = new ArrayDeque<>();

        @Override
        public Object defaultAction(Node n, Void arg) {
            throw new IllegalArgumentException("Not a constant expression: " + n);
        }

        @Override
        public Object defaultAction(NodeList n, Void arg) {
            throw new IllegalArgumentException("Not a constant expression: " + n);
        }

        private Object evaluate(VariableDeclarator variable) {
            if (path.stream().anyMatch(v -> v == variable)) {
                throw new IllegalArgumentException("Cyclic initializer: " + variable);
            }
            path.push(variable);
            final Object value = variable.getInitializer().orElseThrow().accept(this, null);
            path.pop();
            return cast(value, variable.getType());
        }

        /** Returns the value of the constant variable that a name refers to. */
        private Object evaluate(ResolvedValueDeclaration declaration) {
            final Node node = declaration.toAst().orElseThrow();
            if (!(node instanceof NodeWithVariables<?> variables) || !isFinal(node)) {
                throw new IllegalArgumentException("Not a constant variable: " + declaration);
            }
            return evaluate(variables.getVariables().stream()
                    .filter(v -> v.getNameAsString().equals(declaration.getName()))
                    .findFirst().orElseThrow());
        }

        /**
         * Returns whether a declaration of fields or local variables is final. Fields of an
         * interface are final without the modifier (JLS 9.3), except for JML instance fields.
         */
        private static boolean isFinal(Node declaration) {
            if (declaration instanceof FieldDeclaration field) {
                return field.hasModifier(DefaultKeyword.FINAL)
                        || field.isFinal() && !field.hasModifier(DefaultKeyword.JML_INSTANCE);
            }
            return declaration instanceof VariableDeclarationExpr variable
                    && variable.hasModifier(DefaultKeyword.FINAL);
        }

        @Override
        public Object visit(NameExpr n, Void arg) {
            return evaluate(n.resolve());
        }

        /** A qualified name is constant only if its qualifier is a type (JLS 15.29). */
        @Override
        public Object visit(FieldAccessExpr n, Void arg) {
            final ResolvedValueDeclaration field = n.resolve();
            if (field.toAst(FieldDeclaration.class).filter(FieldDeclaration::isStatic).isEmpty()
                    || !isTypeName(n.getScope())) {
                return defaultAction(n, arg);
            }
            return evaluate(field);
        }

        private static boolean isTypeName(Expression scope) {
            if (scope instanceof NameExpr || scope instanceof FieldAccessExpr) {
                try {
                    if (scope instanceof NameExpr name) {
                        name.resolve();
                    } else {
                        scope.asFieldAccessExpr().resolve();
                    }
                    return false;
                } catch (RuntimeException e) {
                    return true;
                }
            }
            return false;
        }

        @Override
        public Object visit(EnclosedExpr n, Void arg) {
            return n.getInner().accept(this, arg);
        }

        @Override
        public Object visit(CastExpr n, Void arg) {
            return cast(n.getExpression().accept(this, arg), n.getType());
        }

        @Override
        public Object visit(ConditionalExpr n, Void arg) {
            final boolean condition = (Boolean) n.getCondition().accept(this, arg);
            final Object then = n.getThenExpr().accept(this, arg);
            final Object otherwise = n.getElseExpr().accept(this, arg);
            final Object value = condition ? then : otherwise;
            if (then.getClass() == otherwise.getClass()) {
                return value;
            }
            return cast(value, typeOfConditional(then, otherwise));
        }

        /** Returns the type of a conditional with two numeric operands (JLS 15.25.2). */
        private static PrimitiveType.Primitive typeOfConditional(Object a, Object b) {
            if (a instanceof Byte && b instanceof Short
                    || a instanceof Short && b instanceof Byte) {
                return PrimitiveType.Primitive.SHORT;
            }
            if (a instanceof Integer i && isRepresentable(i, b)) {
                return typeOf(b);
            }
            if (b instanceof Integer i && isRepresentable(i, a)) {
                return typeOf(a);
            }
            return typeOf(promote(a, b));
        }

        /** Returns whether {@code i} is a value of the type byte, short or char of {@code o}. */
        private static boolean isRepresentable(int i, Object o) {
            return o instanceof Byte && i == (byte) i || o instanceof Short && i == (short) i
                    || o instanceof Character && i == (char) i;
        }

        @Override
        public Object visit(UnaryExpr n, Void arg) {
            final Object value = n.getExpression().accept(this, arg);
            if (n.getOperator() == UnaryExpr.Operator.LOGICAL_COMPLEMENT) {
                return !(Boolean) value;
            }
            final Number number = promote(value);
            return switch (n.getOperator()) {
                case PLUS -> number;
                case MINUS -> switch (number) {
                    case Integer i -> -i;
                    case Long l -> -l;
                    case Float f -> -f;
                    default -> -number.doubleValue();
                };
                case BITWISE_COMPLEMENT -> switch (number) {
                    case Integer i -> ~i;
                    case Long l -> ~l;
                    default -> defaultAction(n, arg);
                };
                default -> defaultAction(n, arg);
            };
        }

        @Override
        public Object visit(BinaryExpr n, Void arg) {
            final Object left = n.getLeft().accept(this, arg);
            final Object right = n.getRight().accept(this, arg);
            if (left instanceof String || right instanceof String) {
                return switch (n.getOperator()) {
                    case PLUS -> left.toString() + right;
                    case EQUALS -> left.equals(right);
                    case NOT_EQUALS -> !left.equals(right);
                    default -> defaultAction(n, arg);
                };
            }
            if (left instanceof Boolean a && right instanceof Boolean b) {
                return switch (n.getOperator()) {
                    case AND, BINARY_AND -> a && b;
                    case OR, BINARY_OR -> a || b;
                    case XOR, NOT_EQUALS -> !a.equals(b);
                    case EQUALS -> a.equals(b);
                    default -> defaultAction(n, arg);
                };
            }
            return switch (n.getOperator()) {
                case LEFT_SHIFT, SIGNED_RIGHT_SHIFT, UNSIGNED_RIGHT_SHIFT ->
                    shift(n, promote(left), promote(right));
                default -> {
                    final Number type = promote(left, right);
                    yield switch (type) {
                        case Integer i -> compute(n, toInt(left), toInt(right));
                        case Long l -> compute(n, promote(left).longValue(),
                            promote(right).longValue());
                        case Float f -> compute(n, promote(left).floatValue(),
                            promote(right).floatValue());
                        default -> compute(n, promote(left).doubleValue(),
                            promote(right).doubleValue());
                    };
                }
            };
        }

        private static int toInt(Object value) {
            return promote(value).intValue();
        }

        private Object shift(BinaryExpr n, Number left, Number right) {
            if (!isIntegral(left) || !isIntegral(right)) {
                return defaultAction(n, null);
            }
            final long distance = right.longValue();
            if (left instanceof Integer i) {
                return switch (n.getOperator()) {
                    case LEFT_SHIFT -> i << distance;
                    case SIGNED_RIGHT_SHIFT -> i >> distance;
                    default -> i >>> distance;
                };
            }
            final long l = left.longValue();
            return switch (n.getOperator()) {
                case LEFT_SHIFT -> l << distance;
                case SIGNED_RIGHT_SHIFT -> l >> distance;
                default -> l >>> distance;
            };
        }

        private static boolean isIntegral(Number n) {
            return n instanceof Integer || n instanceof Long;
        }

        private Object compute(BinaryExpr n, int a, int b) {
            return switch (n.getOperator()) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case MULTIPLY -> a * b;
                case DIVIDE -> a / b;
                case REMAINDER -> a % b;
                case BINARY_AND -> a & b;
                case BINARY_OR -> a | b;
                case XOR -> a ^ b;
                case LESS -> a < b;
                case LESS_EQUALS -> a <= b;
                case GREATER -> a > b;
                case GREATER_EQUALS -> a >= b;
                case EQUALS -> a == b;
                case NOT_EQUALS -> a != b;
                default -> defaultAction(n, null);
            };
        }

        private Object compute(BinaryExpr n, long a, long b) {
            return switch (n.getOperator()) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case MULTIPLY -> a * b;
                case DIVIDE -> a / b;
                case REMAINDER -> a % b;
                case BINARY_AND -> a & b;
                case BINARY_OR -> a | b;
                case XOR -> a ^ b;
                case LESS -> a < b;
                case LESS_EQUALS -> a <= b;
                case GREATER -> a > b;
                case GREATER_EQUALS -> a >= b;
                case EQUALS -> a == b;
                case NOT_EQUALS -> a != b;
                default -> defaultAction(n, null);
            };
        }

        private Object compute(BinaryExpr n, float a, float b) {
            return switch (n.getOperator()) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case MULTIPLY -> a * b;
                case DIVIDE -> a / b;
                case REMAINDER -> a % b;
                default -> compare(n, a, b);
            };
        }

        private Object compute(BinaryExpr n, double a, double b) {
            return switch (n.getOperator()) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case MULTIPLY -> a * b;
                case DIVIDE -> a / b;
                case REMAINDER -> a % b;
                default -> compare(n, a, b);
            };
        }

        private Object compare(BinaryExpr n, double a, double b) {
            return switch (n.getOperator()) {
                case LESS -> a < b;
                case LESS_EQUALS -> a <= b;
                case GREATER -> a > b;
                case GREATER_EQUALS -> a >= b;
                case EQUALS -> a == b;
                case NOT_EQUALS -> a != b;
                default -> defaultAction(n, null);
            };
        }

        /** Unary numeric promotion (JLS 5.6). */
        private static Number promote(Object value) {
            return switch (value) {
                case Character c -> (int) c;
                case Byte b -> b.intValue();
                case Short s -> s.intValue();
                default -> (Number) value;
            };
        }

        /** Returns a number of the type that binary numeric promotion (JLS 5.6) yields. */
        private static Number promote(Object a, Object b) {
            final Number x = promote(a);
            final Number y = promote(b);
            if (x instanceof Double || y instanceof Double) {
                return 0.0;
            }
            if (x instanceof Float || y instanceof Float) {
                return 0.0f;
            }
            if (x instanceof Long || y instanceof Long) {
                return 0L;
            }
            return 0;
        }

        private static PrimitiveType.Primitive typeOf(Object value) {
            return PrimitiveType.Primitive
                    .byBoxedTypeName(value.getClass().getSimpleName()).orElseThrow();
        }

        private static Object cast(Object value, Type type) {
            if (type.isPrimitiveType()) {
                return cast(value, type.asPrimitiveType().getType());
            }
            if (value instanceof String && type.isClassOrInterfaceType()
                    && "java.lang.String".equals(type.resolve().describe())) {
                return value;
            }
            throw new IllegalArgumentException("Not a type of a constant: " + type);
        }

        private static Object cast(Object value, PrimitiveType.Primitive type) {
            if (type == PrimitiveType.Primitive.BOOLEAN) {
                return (Boolean) value;
            }
            final Number n = promote(value);
            return switch (type) {
                // a floating point number is converted to int first (JLS 5.1.3)
                case BYTE -> (byte) (n instanceof Long ? n.longValue() : n.intValue());
                case SHORT -> (short) (n instanceof Long ? n.longValue() : n.intValue());
                case CHAR -> (char) (n instanceof Long ? n.longValue() : n.intValue());
                case INT -> n.intValue();
                case LONG -> n.longValue();
                case FLOAT -> n.floatValue();
                default -> n.doubleValue();
            };
        }

        @Override
        public Object visit(BooleanLiteralExpr n, Void arg) {
            return n.getValue();
        }

        @Override
        public Object visit(CharLiteralExpr n, Void arg) {
            return n.asChar();
        }

        /** The literals 2147483648 and 9223372036854775808L occur only after a minus sign. */
        @Override
        public Object visit(IntegerLiteralExpr n, Void arg) {
            return n.asNumber().intValue();
        }

        @Override
        public Object visit(LongLiteralExpr n, Void arg) {
            return n.asNumber().longValue();
        }

        @Override
        public Object visit(DoubleLiteralExpr n, Void arg) {
            final String value = n.getValue().replace("_", "");
            if (value.endsWith("f") || value.endsWith("F")) {
                return Float.parseFloat(value);
            }
            return Double.parseDouble(value);
        }

        @Override
        public Object visit(StringLiteralExpr n, Void arg) {
            return n.asString();
        }

        @Override
        public Object visit(TextBlockLiteralExpr n, Void arg) {
            return n.asString();
        }
    }

    /**
     * Evaluates constant expressions in KeY's Java AST with the same Java semantics as
     * {@link ConstantExpressionEvaluatorVisitor}.
     */
    private static final class KeyExpressionEvaluator {

        Object evaluate(de.uka.ilkd.key.java.ast.expression.Expression expression) {
            return switch (expression) {
                case IntLiteral i -> (int) i.getValue();
                case LongLiteral l -> l.getValue();
                case CharLiteral c -> (char) c.getValue();
                case BooleanLiteral b -> b.getValue();
                case StringLiteral s -> s.getContent();
                case FloatLiteral f -> parseFloat(f.getValue());
                case DoubleLiteral d -> parseDouble(d.getValue());
                case ParenthesizedExpression p -> evaluate(p.getExpressionAt(0));
                case UnaryOperator u -> unary(u);
                case BinaryOperator b -> binary(b);
                case TypeCast t -> cast(evaluate(t.getExpressionAt(0)), t.getTypeReference());
                case Conditional c -> conditional(c);
                case ProgramVariable v -> evaluateConstant(v);
                case FieldReference f -> evaluateFieldReference(f);
                default -> throw new IllegalArgumentException(
                    "Not a constant expression: " + expression);
            };
        }

        private Object evaluateFieldReference(FieldReference reference) {
            if (!isConstantVariableReference(reference)) {
                throw new IllegalArgumentException(
                    "Not a constant variable reference: " + reference);
            }
            return evaluateConstant(reference.getProgramVariable());
        }

        /**
         * A constant variable is referenced by a simple name or a type-qualified static field
         * (JLS 15.29). Instance receivers such as {@code this.I} or {@code other.I} do not qualify.
         */
        private static boolean isConstantVariableReference(FieldReference reference) {
            if (reference.isSimpleName()) {
                final ReferencePrefix prefix = reference.getReferencePrefix();
                return prefix == null || prefix instanceof ThisReference
                        && reference.getProgramVariable().isMember();
            }
            final ReferencePrefix prefix = reference.getReferencePrefix();
            return prefix instanceof TypeReference && reference.getProgramVariable().isStatic();
        }

        private static float parseFloat(String value) {
            String text = value.replace("_", "");
            if (text.endsWith("f") || text.endsWith("F")) {
                text = text.substring(0, text.length() - 1);
            }
            return Float.parseFloat(text);
        }

        private static double parseDouble(String value) {
            String text = value.replace("_", "");
            if (text.endsWith("f") || text.endsWith("F")) {
                text = text.substring(0, text.length() - 1);
                return Float.parseFloat(text);
            }
            if (text.endsWith("d") || text.endsWith("D")) {
                text = text.substring(0, text.length() - 1);
            }
            return Double.parseDouble(text);
        }

        private Object evaluateConstant(ProgramVariable variable) {
            Literal value = variable.getCompileTimeConstant();
            if (value == null) {
                throw new IllegalArgumentException("Not a constant variable: " + variable);
            }
            return evaluate(value);
        }

        private Object unary(UnaryOperator operator) {
            final Object value = evaluate(operator.getExpressionAt(0));
            if (operator.getKind() == UnaryOperatorKind.LOGICAL_NOT) {
                return !(Boolean) value;
            }
            final Number number = promote(value);
            return switch (operator.getKind()) {
                case POSITIVE -> number;
                case NEGATIVE -> switch (number) {
                    case Integer i -> -i;
                    case Long l -> -l;
                    case Float f -> -f;
                    default -> -number.doubleValue();
                };
                case BINARY_NOT -> switch (number) {
                    case Integer i -> ~i;
                    case Long l -> ~l;
                    default -> throw new IllegalArgumentException(
                        "Not an integral constant: " + operator);
                };
                default -> throw new IllegalArgumentException(
                    "Not a constant expression: " + operator);
            };
        }

        private Object binary(BinaryOperator operator) {
            final Object left = evaluate(operator.getExpressionAt(0));
            final Object right = evaluate(operator.getExpressionAt(1));
            if (left instanceof String || right instanceof String) {
                return switch (operator.getKind()) {
                    case PLUS -> left.toString() + right;
                    case EQUALS -> left.equals(right);
                    case NOT_EQUALS -> !left.equals(right);
                    default -> throw new IllegalArgumentException(
                        "Not a constant expression: " + operator);
                };
            }
            if (left instanceof Boolean a && right instanceof Boolean b) {
                return switch (operator.getKind()) {
                    case LOGICAL_AND, BINARY_AND -> a && b;
                    case LOGICAL_OR, BINARY_OR -> a || b;
                    case BINARY_XOR, NOT_EQUALS -> !a.equals(b);
                    case EQUALS -> a.equals(b);
                    default -> throw new IllegalArgumentException(
                        "Not a constant expression: " + operator);
                };
            }
            return switch (operator.getKind()) {
                case SHIFT_LEFT, SHIFT_RIGHT, UNSIGNED_SHIFT_RIGHT ->
                    shift(operator.getKind(), promote(left), promote(right));
                default -> {
                    final Number type = promote(left, right);
                    yield switch (type) {
                        case Integer i -> compute(operator.getKind(), toInt(left), toInt(right));
                        case Long l -> compute(operator.getKind(), promote(left).longValue(),
                            promote(right).longValue());
                        case Float f -> compute(operator.getKind(), promote(left).floatValue(),
                            promote(right).floatValue());
                        default -> compute(operator.getKind(), promote(left).doubleValue(),
                            promote(right).doubleValue());
                    };
                }
            };
        }

        private static int toInt(Object value) {
            return promote(value).intValue();
        }

        private static Object shift(BinaryOperatorKind kind, Number left, Number right) {
            if (!isIntegral(left) || !isIntegral(right)) {
                throw new IllegalArgumentException("Not an integral shift");
            }
            final long distance = right.longValue();
            if (left instanceof Integer i) {
                return switch (kind) {
                    case SHIFT_LEFT -> i << distance;
                    case SHIFT_RIGHT -> i >> distance;
                    default -> i >>> distance;
                };
            }
            final long l = left.longValue();
            return switch (kind) {
                case SHIFT_LEFT -> l << distance;
                case SHIFT_RIGHT -> l >> distance;
                default -> l >>> distance;
            };
        }

        private static boolean isIntegral(Number n) {
            return n instanceof Integer || n instanceof Long;
        }

        private static Object compute(BinaryOperatorKind kind, int a, int b) {
            return switch (kind) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case TIMES -> a * b;
                case DIVIDE -> a / b;
                case MODULO -> a % b;
                case BINARY_AND -> a & b;
                case BINARY_OR -> a | b;
                case BINARY_XOR -> a ^ b;
                case LESS_THAN -> a < b;
                case LESS_OR_EQUALS -> a <= b;
                case GREATER_THAN -> a > b;
                case GREATER_OR_EQUALS -> a >= b;
                case EQUALS -> a == b;
                case NOT_EQUALS -> a != b;
                default -> throw new IllegalArgumentException("Not a constant operation: " + kind);
            };
        }

        private static Object compute(BinaryOperatorKind kind, long a, long b) {
            return switch (kind) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case TIMES -> a * b;
                case DIVIDE -> a / b;
                case MODULO -> a % b;
                case BINARY_AND -> a & b;
                case BINARY_OR -> a | b;
                case BINARY_XOR -> a ^ b;
                case LESS_THAN -> a < b;
                case LESS_OR_EQUALS -> a <= b;
                case GREATER_THAN -> a > b;
                case GREATER_OR_EQUALS -> a >= b;
                case EQUALS -> a == b;
                case NOT_EQUALS -> a != b;
                default -> throw new IllegalArgumentException("Not a constant operation: " + kind);
            };
        }

        private static Object compute(BinaryOperatorKind kind, float a, float b) {
            return switch (kind) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case TIMES -> a * b;
                case DIVIDE -> a / b;
                case MODULO -> a % b;
                default -> compare(kind, a, b);
            };
        }

        private static Object compute(BinaryOperatorKind kind, double a, double b) {
            return switch (kind) {
                case PLUS -> a + b;
                case MINUS -> a - b;
                case TIMES -> a * b;
                case DIVIDE -> a / b;
                case MODULO -> a % b;
                default -> compare(kind, a, b);
            };
        }

        private static Object compare(BinaryOperatorKind kind, double a, double b) {
            return switch (kind) {
                case LESS_THAN -> a < b;
                case LESS_OR_EQUALS -> a <= b;
                case GREATER_THAN -> a > b;
                case GREATER_OR_EQUALS -> a >= b;
                case EQUALS -> a == b;
                case NOT_EQUALS -> a != b;
                default -> throw new IllegalArgumentException("Not a constant comparison: " + kind);
            };
        }

        private static Number promote(Object value) {
            return switch (value) {
                case Character c -> (int) c;
                case Byte b -> b.intValue();
                case Short s -> s.intValue();
                default -> (Number) value;
            };
        }

        private static Number promote(Object a, Object b) {
            final Number x = promote(a);
            final Number y = promote(b);
            if (x instanceof Double || y instanceof Double) {
                return 0.0;
            }
            if (x instanceof Float || y instanceof Float) {
                return 0.0f;
            }
            if (x instanceof Long || y instanceof Long) {
                return 0L;
            }
            return 0;
        }

        private static Object cast(Object value, TypeReference type) {
            final de.uka.ilkd.key.java.ast.abstraction.Type javaType =
                type.getKeYJavaType().getJavaType();
            if (javaType instanceof de.uka.ilkd.key.java.ast.abstraction.PrimitiveType primitive) {
                return cast(value, primitive);
            }
            if (value instanceof String
                    && "java.lang.String".equals(type.getKeYJavaType().getFullName())) {
                return value;
            }
            throw new IllegalArgumentException("Not a type of a constant: " + type);
        }

        private static Object cast(Object value,
                de.uka.ilkd.key.java.ast.abstraction.PrimitiveType type) {
            switch (type.getName()) {
                case "boolean" -> {
                    return (Boolean) value;
                }
                case "byte", "short", "char", "int", "long", "float", "double" -> {
                    final Number n = promote(value);
                    return switch (type.getName()) {
                        case "byte" -> (byte) (n instanceof Long ? n.longValue() : n.intValue());
                        case "short" -> (short) (n instanceof Long ? n.longValue() : n.intValue());
                        case "char" -> (char) (n instanceof Long ? n.longValue() : n.intValue());
                        case "int" -> n.intValue();
                        case "long" -> n.longValue();
                        case "float" -> n.floatValue();
                        case "double" -> n.doubleValue();
                        default -> throw new IllegalArgumentException(
                            "Not a type of a constant: " + type);
                    };
                }
                default -> throw new IllegalArgumentException("Not a type of a constant: " + type);
            }
        }

        private Object conditional(Conditional conditional) {
            final boolean condition = (Boolean) evaluate(conditional.getExpressionAt(0));
            final Object then = evaluate(conditional.getExpressionAt(1));
            final Object otherwise = evaluate(conditional.getExpressionAt(2));
            final Object value = condition ? then : otherwise;
            if (then.getClass() == otherwise.getClass()) {
                return value;
            }
            return cast(value, typeOfConditional(then, otherwise));
        }

        private static de.uka.ilkd.key.java.ast.abstraction.PrimitiveType typeOfConditional(
                Object a, Object b) {
            if (a instanceof Byte && b instanceof Short
                    || a instanceof Short && b instanceof Byte) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_SHORT;
            }
            if (a instanceof Integer i && isRepresentable(i, b)) {
                return typeOf(b);
            }
            if (b instanceof Integer i && isRepresentable(i, a)) {
                return typeOf(a);
            }
            return typeOf(promote(a, b));
        }

        private static boolean isRepresentable(int i, Object o) {
            return o instanceof Byte && i == (byte) i || o instanceof Short && i == (short) i
                    || o instanceof Character && i == (char) i;
        }

        private static de.uka.ilkd.key.java.ast.abstraction.PrimitiveType typeOf(Object value) {
            if (value instanceof Boolean) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_BOOLEAN;
            }
            if (value instanceof Character) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_CHAR;
            }
            if (value instanceof Byte) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_BYTE;
            }
            if (value instanceof Short) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_SHORT;
            }
            if (value instanceof Long) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_LONG;
            }
            if (value instanceof Float) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_FLOAT;
            }
            if (value instanceof Double) {
                return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_DOUBLE;
            }
            return de.uka.ilkd.key.java.ast.abstraction.PrimitiveType.JAVA_INT;
        }
    }
}
