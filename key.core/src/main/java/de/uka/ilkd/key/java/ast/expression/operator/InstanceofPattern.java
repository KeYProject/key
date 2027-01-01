/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.pattern.Pattern;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

/**
 * Instanceof with pattern matching (Java 16+).
 *
 * <p>
 * Supports both a type pattern ({@code expr instanceof Type varName}) and a record pattern
 * ({@code expr instanceof Record(int x, ...)}). The variables declared by the pattern are bound as
 * local variables where the pattern is definitely matched.
 *
 * <p>
 * There is a single node class for every pattern kind because the node itself has no
 * kind-specific state. Its shape is always {@code lhs instanceof <pattern>}, and everything that
 * differs between the kinds -- the tested type and the bound variable of a type pattern, the
 * component patterns of a record pattern -- is state of the {@link Pattern} child. The kind is
 * therefore encoded by that child, not by the instanceof node: visitors dispatch on
 * {@code TypePattern}, {@code AnyPattern} and {@code RecordPattern}, and code that cares about the
 * kind inspects {@link #getPattern()}. Splitting this class would duplicate the {@link ExtList}
 * constructor and the visitor method without removing any of those pattern switches.
 *
 * <p>
 * The top-level pattern is always a {@code TypePattern} or a {@code RecordPattern};
 * {@code AnyPattern} only occurs as a component of a record pattern, because JLS 14.30.1 resolves
 * a type pattern to a match-all pattern only when it is matched against a record component. The
 * type reference stored here mirrors the type tested by the pattern; it is kept as a field
 * because {@link TypeOperator} models {@code expr instanceof Type} uniformly.
 *
 * @see Pattern
 * @see TypeOperator
 * @see #getPattern()
 */
@NullMarked
public class InstanceofPattern extends TypeOperator {
    protected final Pattern pattern;

    public InstanceofPattern(ExtList children) {
        super(children);
        assert this.children.size() == 1 && typeReference != null
                : "InstanceofPattern has an expression, a type and a pattern";
        this.pattern = Objects.requireNonNull(children.get(Pattern.class));
    }

    public InstanceofPattern(Expression lhs, TypeReference type, Pattern pattern) {
        super(lhs, type);
        this.pattern = Objects.requireNonNull(pattern);
    }

    public InstanceofPattern(PositionInfo pi, List<Comment> c, Expression lhs, TypeReference type,
            Pattern pattern) {
        super(pi, c, ImmutableList.of(lhs), type);
        this.pattern = Objects.requireNonNull(pattern);
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    public int getChildCount() {
        return 3;
    }

    public SourceElement getLastElement() {
        return pattern;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index an index into this node's "virtual" child array
     * @return the program element at the given position
     * @throws ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds
     */
    public ProgramElement getChildAt(int index) {
        return switch (index) {
            case 0 -> children.get(0);
            case 1 -> typeReference;
            case 2 -> pattern;
            default -> throw new IllegalStateException("Unexpected value: " + index);
        };
    }

    /**
     * Get arity.
     *
     * @return the int value.
     */
    public int getArity() {
        return 1;
    }

    /**
     * Get precedence.
     *
     * @return the int value.
     */
    public int getPrecedence() {
        return 5;
    }

    /**
     * Get notation.
     *
     * @return the int value.
     */
    public int getNotation() {
        return POSTFIX;
    }

    /**
     * Get the pattern matched by this instanceof expression.
     *
     * @return the pattern, never {@code null}
     */
    public Pattern getPattern() {
        return pattern;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnInstanceofPattern(this);
    }

    public KeYJavaType getKeYJavaType(Services javaServ) {
        return javaServ.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_BOOLEAN);
    }

    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        return getKeYJavaType(javaServ);
    }
}
