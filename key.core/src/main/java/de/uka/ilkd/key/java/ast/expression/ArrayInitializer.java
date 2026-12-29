/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression;

import java.util.List;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;


/**
 * An ArrayInitializer is a valid expression exclusively for initializing ArrayTypes. Any other
 * expressions are suited for any expression node. These rules could have been expressed by
 * appropriate types, but these solutions would require a couple of new interfaces which did not
 * seem adequate. The parent expression is either another ArrayInitializer (nested blocks) or a
 * VariableDeclaration.
 */
public class ArrayInitializer extends JavaNonTerminalProgramElement
        implements Expression, ExpressionContainer {


    protected final ImmutableListArray<Expression> children;
    protected final KeYJavaType kjt;

    /**
     * Array initializer.
     *
     * @param list
     *        with all children. May contain: several of Expression (as the initializing
     *        expression) Comments
     */
    public ArrayInitializer(ExtList list, KeYJavaType kjt) {
        super(list);
        assert kjt != null;
        this.kjt = kjt;
        this.children =
            ImmutableList.asArray(list.collect(Expression.class));
    }


    /**
     * create a new array initializer with the given expressions as elements.
     *
     * @param expressions
     *        a list of all contained elements
     */
    public ArrayInitializer(Expression[] expressions, KeYJavaType kjt) {
        super();
        assert kjt != null;
        this.kjt = kjt;
        this.children = ImmutableList.asArray(expressions);
    }

    public ArrayInitializer(PositionInfo pi, List<Comment> c, ImmutableList<Expression> children,
            KeYJavaType keyJavaType) {
        super(pi, c);
        this.kjt = keyJavaType;
        this.children = ImmutableList.asArray(children);
    }

    /**
     * Copies the given array initializer, replacing its expressions while preserving position,
     * comments, and KeY Java type.
     *
     * @param source the initializer to copy metadata from
     * @param children the new expressions
     */
    public ArrayInitializer(ArrayInitializer source, ImmutableList<Expression> children) {
        this(source.getPositionInfo(), List.of(source.getComments()), children, source.kjt);
    }

    /**
     * Copies the given array initializer, replacing its expressions and KeY Java type while
     * preserving position and comments.
     *
     * @param source the initializer to copy metadata from
     * @param children the new expressions
     * @param kjt the new KeY Java type
     */
    public ArrayInitializer(ArrayInitializer source, ImmutableList<Expression> children,
            KeYJavaType kjt) {
        this(source.getPositionInfo(), List.of(source.getComments()), children, kjt);
    }


    @Override
    public int getChildCount() {
        return (children != null) ? children.size() : 0;
    }


    @Override
    public ProgramElement getChildAt(int index) {
        if (children != null) {
            return children.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    @Override
    public int getExpressionCount() {
        return (children != null) ? children.size() : 0;
    }


    @Override
    public Expression getExpressionAt(int index) {
        if (children != null) {
            return children.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    @Override
    public void visit(Visitor v) {
        v.performActionOnArrayInitializer(this);
    }

    @Override
    public boolean equals(Object o) {
        if (this == o)
            return true;
        if (o == null || getClass() != o.getClass())
            return false;
        return ((ArrayInitializer) o).kjt.equals(kjt) && super.equals(o);
    }

    /**
     * Get arguments.
     *
     * @return the wrapped argument array
     */
    public ImmutableList<Expression> getArguments() {
        return children;
    }


    @Override
    public KeYJavaType getKeYJavaType(Services javaServ, ExecutionContext ec) {
        return kjt;
    }
}
