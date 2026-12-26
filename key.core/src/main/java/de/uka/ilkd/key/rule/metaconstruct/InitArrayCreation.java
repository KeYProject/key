/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.LinkedList;
import java.util.Objects;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.expression.ArrayInitializer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.expression.operator.BinaryOperator;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.ast.statement.For;
import de.uka.ilkd.key.java.ast.statement.If;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.VariableNamer;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.NameRecorder;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

/**
 * Split an array creation expression with explicit array initializer, creating a creation
 * expression with dimension expression and a list of assignments (-> Java language specification,
 * 15.10)
 *
 * This meta construct delivers the creation expression
 */
@TransformerMeta(name = "#initArrayCreation")
@NullMarked
public class InitArrayCreation extends InitArray {

    private final SchemaVariable newObjectSV;
    private final static String createArrayName = "$createArray";

    public InitArrayCreation(SchemaVariable newObjectSV, ProgramElement newExpr) {
        super("#initArrayCreation", newExpr);
        this.newObjectSV = newObjectSV;
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return newObjectSV == null ? ImmutableList.of(body())
                : ImmutableList.of((ProgramElement) newObjectSV, body());
    }

    /**
     * trying to create an array of negative length causes a
     * {@link NegativeArraySizeException} to be thrown. The if statement implementing this
     * behaviour is created by this method.
     *
     * @param cond the Expression representing the guard checking if the given length is negative or
     *        not
     * @param services the Services offering access to the type model
     * @return an if statement throwing a NegativeArraySizeException if cond is evaluated to false
     */
    private If checkNegativeDimension(Expression cond, Services services) {
        final New exception = KeYJavaASTFactory.newOperator(Objects.requireNonNull(
            services.getJavaInfo().getKeYJavaType("java.lang.NegativeArraySizeException"),
            "no KeYJavaType for NegativeArraySizeException"));

        return KeYJavaASTFactory.ifThen(cond, KeYJavaASTFactory.throwClause(exception));
    }

    /**
     * creates statements for
     * <ol>
     * <li>evaluation of the dimension expressions,
     * <li>
     * <li>check if a dimension is non-negative</li>
     * </ol>
     * and adds them to given list of statements. Further more the new declared program variables
     * initialised with the evaluated dimension expressions are returned
     *
     * @param bodyStmnts the LinkedList of statements where the new statements are inserted
     * @param dimExpr the ArrayOf<Expression> which describe the array's dimensions
     * @param services the Services object
     */
    private ProgramVariable[] evaluateAndCheckDimensionExpressions(LinkedList<Statement> bodyStmnts,
            ImmutableList<Expression> dimExpr, Services services) {

        Expression checkDimensions = BooleanLiteral.FALSE;
        ProgramVariable[] pvars = new ProgramVariable[dimExpr.size()];
        final NameRecorder nameRecorder = services.getNameRecorder();
        final VariableNamer varNamer = services.getVariableNamer();
        final KeYJavaType intType = Objects.requireNonNull(
            services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_INT),
            "no KeYJavaType for int");

        for (int i = 0; i < pvars.length; i++) {
            // first check for previously saved name
            Name proposedName = null;
            for (var name : nameRecorder.getSetProposals()) {
                if (name.toString().startsWith("dim" + i + VariableNamer.TEMP_INDEX_SEPARATOR)) {
                    proposedName = name;
                    break;
                }
            }
            final ProgramElementName name;
            if (proposedName != null) {
                name = new ProgramElementName(proposedName.toString());
            } else {
                // if there is no previous name, create a new one
                name = varNamer.getTemporaryNameProposal("dim" + i);
                nameRecorder.addProposal(new Name(name.getProgramName()));
            }

            final LocalVariableDeclaration argDecl =
                KeYJavaASTFactory.declare(name, dimExpr.get(i), new TypeRef(intType));
            pvars[i] = (ProgramVariable) argDecl.getVariables().get(0).getProgramVariable();

            bodyStmnts.add(argDecl);
            final BinaryOperator negativeDimension =
                KeYJavaASTFactory.lessThanZeroOperator(pvars[i]);
            if (i == 0) {
                checkDimensions = negativeDimension;
            } else {
                checkDimensions =
                    KeYJavaASTFactory.logicalOrOperator(checkDimensions, negativeDimension);
            }
        }

        bodyStmnts.add(checkNegativeDimension(checkDimensions, services));

        return pvars;
    }

    /**
     * creates an array of dimension <code>dimensions.length</code>
     */
    private void createNDimensionalArray(LinkedList<Statement> bodyStmnts, Expression resultVar,
            KeYJavaType arrayType, ProgramVariable[] dimensions, Services services) {
        assert dimensions.length > 0;
        bodyStmnts.add(KeYJavaASTFactory.assign(resultVar,
            KeYJavaASTFactory.methodCall(arrayType, createArrayName, dimensions[0])));

        if (dimensions.length > 1) {
            Expression[] baseDim = new Expression[dimensions.length - 1];
            System.arraycopy(dimensions, 1, baseDim, 0, dimensions.length - 1);
            final VariableNamer varNamer = services.getVariableNamer();
            final KeYJavaType intType = Objects.requireNonNull(
                services.getJavaInfo().getKeYJavaType(PrimitiveType.JAVA_INT),
                "no KeYJavaType for int");
            final ProgramElementName name = varNamer.getTemporaryNameProposal("i");
            final LocalVariableDeclaration forInit =
                KeYJavaASTFactory.declare(name, KeYJavaASTFactory.zeroLiteral(),
                    new TypeRef(intType));

            final ProgramVariable pv =
                (ProgramVariable) forInit.getVariables().get(0).getProgramVariable();

            if (!(arrayType.getJavaType() instanceof ArrayType arrayBaseType)) {
                throw new AssertionError("Not an array type: " + arrayType);
            }
            TypeReference baseTypeRef = arrayBaseType.getBaseType();
            final KeYJavaType baseType = Objects.requireNonNull(baseTypeRef.getKeYJavaType(),
                "no KeYJavaType for base type " + baseTypeRef);
            // Counts also the dimensions without a size (JLS 15.10.1).
            final int baseDimensions = ((ArrayType) Objects.requireNonNull(baseType.getJavaType(),
                "no JavaType for base type " + baseType)).getDimension();

            for (int i = 0; i < baseDimensions; i++) {
                final Type refType = Objects.requireNonNull(baseTypeRef.getKeYJavaType(),
                    "no KeYJavaType for base type " + baseTypeRef).getJavaType();
                if (!(refType instanceof ArrayType at)) {
                    throw new AssertionError("Not an array type: " + refType);
                }
                baseTypeRef = at.getBaseType();
            }

            final For forLoop = KeYJavaASTFactory.forLoop(KeYJavaASTFactory.loopInit(forInit),
                KeYJavaASTFactory.lessThanGuard(pv, dimensions[0]),
                KeYJavaASTFactory.postIncrementForUpdates(pv),
                KeYJavaASTFactory.assign(
                    KeYJavaASTFactory.arrayFieldAccess((ReferencePrefix) resultVar, pv),
                    KeYJavaASTFactory.newArray(baseTypeRef, baseDimensions, baseDim, baseType)));

            bodyStmnts.add(forLoop);
        }
    }

    /**
     * executes an array creation without initializers involved
     */
    private ProgramElement arrayCreationWithoutInitializers(Expression newObject, NewArray na,
            Services services) {

        final LinkedList<Statement> bodyStmnts = new LinkedList<>();

        final ProgramVariable[] dimensions =
            evaluateAndCheckDimensionExpressions(bodyStmnts, na.getArguments(), services);

        final KeYJavaType arrayType = na.getKeYJavaType(services);

        createNDimensionalArray(bodyStmnts, newObject, arrayType, dimensions, services);

        return KeYJavaASTFactory.block(bodyStmnts);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {

        final Expression array = Objects.requireNonNull(svInst.getInstantiation(newObjectSV),
            "no instantiation of " + newObjectSV);

        NewArray na;
        if (pe instanceof NewArray) {
            na = (NewArray) pe;
            if (na.getArrayInitializer() == null) {
                return new ProgramElement[] {
                    arrayCreationWithoutInitializers(array, na, services) };
            }
        } else if (pe instanceof ArrayInitializer init) {
            final KeYJavaType kjt = Objects.requireNonNull(
                array.getKeYJavaType(services, svInst.getExecutionContext()),
                "no KeYJavaType for " + array);
            if (!(kjt.getJavaType() instanceof ArrayType arrayType)) {
                throw new RuntimeException(
                    "Array dimension does not match its definition. This is a Java syntax error.",
                    e);
            }
            final int dimension = arrayType.getDimension();
            Type baseType = arrayType;
            TypeReference baseTypeRef = null;
            while (baseType instanceof ArrayType) {
                baseTypeRef = ((ArrayType) baseType).getBaseType();
                baseType = Objects.requireNonNull(baseTypeRef.getKeYJavaType(),
                    "no KeYJavaType for base type " + baseTypeRef);
            }
            // XXX known issue: multi-dimensional array new declarations are
            // displayed improperly
            na = KeYJavaASTFactory.newArray(Objects.requireNonNull(baseTypeRef,
                "no base type reference for " + kjt), dimension, init, kjt);
        } else {
            return new ProgramElement[] { pe };
        }

        final int arrayLength = Objects.requireNonNull(na.getArrayInitializer(),
            "no array initializer in " + na).getArguments().size();

        final Statement[] body = new Statement[2 * arrayLength + 1];
        final ProgramVariable[] vars = evaluateInitializers(body, na, services);

        body[arrayLength] = KeYJavaASTFactory.assign(array, createArrayCreation(na));

        createArrayAssignments(arrayLength + 1, body, vars, (ReferencePrefix) array, na);

        return new ProgramElement[] { KeYJavaASTFactory.block(body) };
    }

}
