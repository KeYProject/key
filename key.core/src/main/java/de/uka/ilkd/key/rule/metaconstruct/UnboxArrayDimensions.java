/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import de.uka.ilkd.key.java.AutoboxingTypeUtils;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.ArrayInitializer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ParenthesizedExpression;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

/**
 * Unboxes wrapper array creation dimension expressions ({@code Byte}, {@code Short},
 * {@code Character} or {@code Integer}) to {@code int} before the generic array creation
 * lowering. The array type reference, including type-use annotations, is preserved.
 */
@TransformerMeta(name = "#unboxArrayDimensions")
public final class UnboxArrayDimensions extends ProgramTransformer {

    /**
     * Creates the meta construct.
     *
     * @param arrayCreation schema variable standing for the array creation expression
     */
    public UnboxArrayDimensions(SchemaVariable arrayCreation) {
        super("#unboxArrayDimensions", (ProgramSV) arrayCreation);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        if (!(pe instanceof NewArray newArray)) {
            return new ProgramElement[] { pe };
        }
        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType intType = javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT);
        List<Expression> dimensions = new ArrayList<>();
        boolean changed = false;
        int dimensionCount = newArray.getArrayInitializer() == null
                ? newArray.getExpressionCount()
                : newArray.getExpressionCount() - 1;
        for (int i = 0; i < dimensionCount; i++) {
            Expression dimension = newArray.getExpressionAt(i);
            if (dimension == null || dimension instanceof ArrayInitializer) {
                continue;
            }
            Expression converted = unbox(dimension, services, insts, javaInfo, intType);
            if (converted != dimension) {
                changed = true;
            }
            dimensions.add(converted);
        }
        if (!changed) {
            return new ProgramElement[] { newArray };
        }
        List<Comment> comments = Arrays.asList(newArray.getComments());
        NewArray result = new NewArray(newArray.getPositionInfo(), comments,
            ImmutableList.fromList(dimensions), newArray.getTypeReference(),
            newArray.getKeYJavaType(), newArray.getDimensions(),
            newArray.getArrayInitializer());
        return new ProgramElement[] { result };
    }

    private static Expression unbox(Expression dimension, Services services,
            SVInstantiations insts, JavaInfo javaInfo, KeYJavaType intType) {
        KeYJavaType type;
        try {
            type = dimension.getKeYJavaType(services, insts.getExecutionContext());
        } catch (RuntimeException e) {
            return dimension;
        }
        PrimitiveType primitive = AutoboxingTypeUtils.primitiveFor(type, javaInfo);
        if (primitive == null
                || !AutoboxingTypeUtils.isPrimitiveWidening(primitive, PrimitiveType.JAVA_INT)) {
            return dimension;
        }
        ProgramVariable value = javaInfo.getAttribute("value", type);
        if (value == null) {
            return dimension;
        }
        ReferencePrefix receiver = dimension instanceof ReferencePrefix prefix ? prefix
                : new ParenthesizedExpression(dimension);
        return KeYJavaASTFactory.cast(KeYJavaASTFactory.attribute(receiver, value), intType);
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
