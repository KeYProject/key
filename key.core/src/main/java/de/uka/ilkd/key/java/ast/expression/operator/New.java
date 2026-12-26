/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.expression.operator;

import java.util.List;

import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclarationContainer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ExpressionStatement;
import de.uka.ilkd.key.java.ast.reference.ConstructorReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.ReferenceSuffix;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * The object allocation operator. There are two variants for New:
 * <OL>
 * <LI>Class constructor call <BR>
 * <tt>new XYZ(a<sub>1</sub>, ..., a<sub>n</sub>)</tt> <BR>
 * if getType() instanceof UserType
 * <LI>Anonymous Inner Class definition and construction <BR>
 * <tt>new XYZ(a<sub>1</sub>, ..., a<sub>n</sub>)
 *  { m<sub>1</sub>, ..., m<sub>k</sub> }</tt> <BR>
 * if getType() instanceof UserType {@literal &&} getClassDeclaration() {@literal !=} <tt>null</tt>
 * </OL>
 * The access path is <tt>null</tt> in most cases, except when an inner class constructor is invoked
 * from an outer instance.
 */

public class New extends TypeOperator implements ConstructorReference, ExpressionStatement,
        ReferenceSuffix, TypeDeclarationContainer {


    protected final @Nullable ClassDeclaration anonymousClass;
    protected final ReferencePrefix accessPath;


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. a ClassDeclaration (in case
     *        of an anonymous class decl) a TypeReference (the referred type) 2 of Expression (the
     *        first Expression as left hand side, the second as right hand side), Comments; does NOT
     *        contain: a ReferencePrefix for the constructor as it might be mixed up with the
     *        TypeReference
     * @param rp
     *        a ReferencePrefix as access path for the constructor
     */
    public New(@NonNull ExtList children, ReferencePrefix rp) {
        super(children);
        anonymousClass = children.get(ClassDeclaration.class);
        accessPath = rp;
    }


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. a ClassDeclaration (in case
     *        of an anonymous class decl) a TypeReference (the referred type) 2 of Expression (the
     *        first Expression as left hand side, the second as right hand side), Comments; does NOT
     *        contain: a ReferencePrefix for the constructor as it might be mixed up with the
     *        TypeReference
     * @param rp
     *        a ReferencePrefix as access path for the constructor
     */
    public New(@NonNull ExtList children, ReferencePrefix rp, PositionInfo pi) {
        super(children, pi);
        anonymousClass = children.get(ClassDeclaration.class);
        accessPath = rp;
    }


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param type
     *        a TypeReference (the referred type)
     * @param rp
     *        a ReferencePrefix as access path for the constructor
     */
    public New(Expression @NonNull [] arguments, TypeReference type, ReferencePrefix rp) {
        super(arguments, type);
        anonymousClass = null;
        accessPath = rp;
    }

    public New(PositionInfo pi, List<Comment> c, ImmutableList<Expression> arguments,
            TypeReference type) {
        super(pi, c, arguments, type);
        anonymousClass = null;
        accessPath = null;
    }

    public New(PositionInfo pi, List<Comment> c, ImmutableList<Expression> arguments,
            TypeReference type, ClassDeclaration anonymousClass) {
        this(pi, c, arguments, type, anonymousClass, null);
    }

    /**
     * Creates an instance creation expression with an access path.
     *
     * @param pi the position of the expression
     * @param c the comments of the expression
     * @param arguments the constructor arguments
     * @param type the created type
     * @param anonymousClass the body of an anonymous class, or null
     * @param rp the enclosing instance <code>o</code> of <code>o.new T()</code>, or null
     */
    public New(PositionInfo pi, List<Comment> c, ImmutableList<Expression> arguments,
            TypeReference type, ClassDeclaration anonymousClass, ReferencePrefix rp) {
        super(pi, c, arguments, type);
        this.anonymousClass = anonymousClass;
        accessPath = rp;
    }


    @Override
    public @NonNull SourceElement getFirstElement() {
        return (accessPath != null) ? accessPath.getFirstElement() : this;
    }

    @Override
    public @NonNull SourceElement getFirstElementIncludingBlocks() {
        return (accessPath != null) ? accessPath.getFirstElementIncludingBlocks() : this;
    }


    @Override
    public @NonNull SourceElement getLastElement() {
        return getChildAt(this.getChildCount() - 1).getLastElement();
    }


    @Override
    public int getArity() {
        return 0;
    }


    @Override
    public int getPrecedence() {
        return 0;
    }


    @Override
    public int getNotation() {
        return PREFIX;
    }


    public @Nullable ClassDeclaration getClassDeclaration() {
        return anonymousClass;
    }


    @Override
    public int getTypeDeclarationCount() {
        return (anonymousClass != null) ? 1 : 0;
    }


    @Override
    public @NonNull TypeDeclaration getTypeDeclarationAt(int index) {
        if (anonymousClass != null && index == 0) {
            return anonymousClass;
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    @Override
    public int getChildCount() {
        int result = 0;
        if (accessPath != null) {
            result++;
        }
        if (typeReference != null) {
            result++;
        }
        if (children != null) {
            result += children.size();
        }
        if (anonymousClass != null) {
            result++;
        }
        return result;
    }


    @Override
    public @NonNull ProgramElement getChildAt(int index) {
        int len;
        if (accessPath != null) {
            if (index == 0) {
                return accessPath;
            }
            index--;
        }
        if (typeReference != null) {
            if (index == 0) {
                return typeReference;
            }
            index--;
        }
        if (children != null) {
            len = children.size();
            if (len > index) {
                return children.get(index);
            }
            index -= len;
        }
        if (anonymousClass != null) {
            if (index == 0) {
                return anonymousClass;
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    /**
     * Get reference prefix.
     *
     * @return the reference prefix.
     */
    @Override
    public @NonNull ReferencePrefix getReferencePrefix() {
        return accessPath;
    }


    @Override
    public void visit(@NonNull Visitor v) {
        v.performActionOnNew(this);
    }


    public @NonNull ReferencePrefix setReferencePrefix(ReferencePrefix r) {
        return this;
    }
}
