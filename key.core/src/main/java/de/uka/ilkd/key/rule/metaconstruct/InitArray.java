/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Objects;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.expression.ArrayInitializer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.util.Debug;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

/**
 * Split an array creation expression with explicit array initializer, creating a creation
 * expression with dimension expression and a list of assignments (-> Java language specification,
 * 15.10)
 */
@NullMarked
public abstract class InitArray extends ProgramTransformer {

    protected InitArray(String name, ProgramElement body) {
        super(name, body);
    }

    /**
     * Extract the variable initializers from the array initializer
     */
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // null means "not applicable"
                                                                  // here
    protected ImmutableList<Expression> extractInitializers(NewArray p_creationExpression) {

        Debug.assertTrue(p_creationExpression instanceof NewArray, "Don't know how to handle ",
            p_creationExpression);

        ArrayInitializer aInit = p_creationExpression.getArrayInitializer();

        if (aInit == null)
        // nothing to do for us
        {
            return null;
        }

        return aInit.getArguments();
    }

    protected KeYJavaType getElementType(NewArray p_creationExpression) {
        Debug.assertTrue(p_creationExpression instanceof NewArray, "Don't know how to handle ",
            p_creationExpression);

        KeYJavaType aType = p_creationExpression.getKeYJavaType();

        if (aType.getJavaType() instanceof ArrayType at) {
            return Objects.requireNonNull(at.getBaseType().getKeYJavaType(),
                "no KeYJavaType for base type of " + aType);
        }

        throw new AssertionError("Very strange are arrays of type:" + aType.getJavaType());
    }

    /**
     * Create an array creation expression for an array of the size given by the array initializer
     */
    protected Expression createArrayCreation(NewArray p_creationExpression) {

        ImmutableList<Expression> initializers = extractInitializers(p_creationExpression);

        if (initializers == null) {
            return p_creationExpression;
        }

        KeYJavaType arrayType = p_creationExpression.getKeYJavaType();

        return KeYJavaASTFactory.newArray(p_creationExpression.getTypeReference(),
            p_creationExpression.getDimensions(), KeYJavaASTFactory.intLiteral(initializers.size()),
            arrayType);
    }


    /**
     * The variable initializers have to be evaluated and assigned to temporary variables (the
     * initializers may itself be array initializers, in which case valid creation expressions are
     * created by inserting the new-operator)
     */
    protected ProgramVariable[] evaluateInitializers(Statement[] p_stmnts,
            NewArray p_creationExpression, Services services) {

        ImmutableList<Expression> initializers = extractInitializers(p_creationExpression);

        if (initializers == null) {
            return new ProgramVariable[0];
        }

        KeYJavaType elementType = getElementType(p_creationExpression);

        int i = initializers.size();
        ProgramVariable[] res = new ProgramVariable[i];

        while (i-- != 0) {
            p_stmnts[i] =
                KeYJavaASTFactory.declare(services, "_tmpArray", initializers.get(i),
                    new TypeRef(elementType));
            res[i] = (ProgramVariable) ((LocalVariableDeclaration) p_stmnts[i]).getVariables()
                    .get(0).getProgramVariable();
        }

        return res;
    }

    /**
     * Convert the variable initializers to assignments to the array elements (the initializers may
     * itself be array initializers, in which case valid creation expressions are created by
     * inserting the new-operator)
     */
    protected void createArrayAssignments(int p_start, Statement[] p_statements,
            ProgramVariable[] p_initializers, ReferencePrefix p_array,
            NewArray p_creationExpression) {

        if (p_initializers == null || p_initializers.length == 0) {
            return;
        }

        KeYJavaType elementType = Objects.requireNonNull(p_initializers[0].getKeYJavaType(),
            "no KeYJavaType for initializer " + p_initializers[0]);
        TypeReference baseType = p_creationExpression.getTypeReference();

        int i = p_initializers.length;

        while (i-- != 0) {
            p_statements[p_start + i] =
                createAssignment(p_array, i, p_initializers[i], elementType, baseType);
        }
    }

    /**
     * Convert one variable initializers to an assignment to the appropriate array element (the
     * initializer may itself be an array initializer, in which case a valid creation expression is
     * created by inserting the new-operator)
     */
    protected Statement createAssignment(ReferencePrefix p_array, int p_index,
            Expression p_initializer, KeYJavaType p_elementType, TypeReference p_baseType) {
        if (p_initializer instanceof ArrayInitializer) {
            if (p_elementType.getJavaType() instanceof ArrayType at) {
                p_initializer = KeYJavaASTFactory.newArray(p_baseType, at.getDimension(),
                    (ArrayInitializer) p_initializer, p_elementType);
            } else {
                throw new AssertionError(
                    "Very strange are arrays of type:" + p_elementType.getJavaType());
            }
        }

        Expression indexExpr = KeYJavaASTFactory.intLiteral(p_index);
        Expression lhs = KeYJavaASTFactory.arrayFieldAccess(p_array, indexExpr);

        return KeYJavaASTFactory.assign(lhs, p_initializer);
    }
}
