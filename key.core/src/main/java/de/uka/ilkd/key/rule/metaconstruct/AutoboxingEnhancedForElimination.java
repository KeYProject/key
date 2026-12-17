/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Optional;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.AutoboxingTypeUtils;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ArrayReference;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.ast.statement.EnhancedFor;
import de.uka.ilkd.key.java.ast.statement.For;
import de.uka.ilkd.key.java.ast.statement.IForUpdates;
import de.uka.ilkd.key.java.ast.statement.IGuard;
import de.uka.ilkd.key.java.ast.statement.ILoopInit;
import de.uka.ilkd.key.logic.GenericTermReplacer;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.LoopContract;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.util.collection.ImmutableList;

/**
 * Eliminates an enhanced-for array loop whose loop variable requires boxing or unboxing. The loop
 * specification and loop contracts are retargeted to the generated loop, including replacing
 * {@code \index} with the generated index variable, following
 * {@link EnhancedForElimination}.
 */
@TransformerMeta(name = "#autoboxingEnhancedForElim")
public final class AutoboxingEnhancedForElimination extends ProgramTransformer {

    private static final String ARR = "arr";
    private static final String INDEX = "idx";

    /**
     * Creates the meta construct.
     *
     * @param forStatement the enhanced for loop to eliminate
     */
    public AutoboxingEnhancedForElimination(EnhancedFor forStatement) {
        super("#autoboxingEnhancedForElim", forStatement);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        if (!(pe instanceof EnhancedFor enhancedFor)) {
            return new ProgramElement[] { pe };
        }
        final Expression expression = enhancedFor.getGuardExpression();
        final ExecutionContext ec = svInst.getContextInstantiation() == null ? null
                : svInst.getContextInstantiation().activeStatementContext();
        final KeYJavaType arrayType;
        try {
            arrayType = expression.getKeYJavaType(services, ec);
        } catch (RuntimeException e) {
            return new ProgramElement[] { enhancedFor };
        }
        if (!(arrayType.getJavaType() instanceof ArrayType javaArrayType)) {
            return new ProgramElement[] { enhancedFor };
        }
        final KeYJavaType elementType = javaArrayType.getBaseType().getKeYJavaType();
        final LocalVariableDeclaration lvd = enhancedFor.getVariableDeclaration();
        if (lvd == null || lvd.getVariables().size() != 1
                || !(lvd.getVariables().get(0)
                        .getProgramVariable() instanceof ProgramVariable loopVariable)) {
            return new ProgramElement[] { enhancedFor };
        }
        final KeYJavaType loopVariableType = loopVariable.getKeYJavaType();
        final JavaInfo javaInfo = services.getJavaInfo();

        final KeYJavaType wrapper = elementType.getJavaType() instanceof PrimitiveType
                ? AutoboxingTypeUtils.boxingWrapper(elementType, loopVariableType, javaInfo)
                : null;
        final KeYJavaType unboxedType = wrapper == null
                && AutoboxingTypeUtils.primitiveFor(elementType, javaInfo) != null
                && loopVariableType.getJavaType() instanceof PrimitiveType
                        ? loopVariableType
                        : null;
        if (wrapper == null && unboxedType == null) {
            return new ProgramElement[] { enhancedFor };
        }
        if (unboxedType != null
                && !AutoboxingTypeUtils.isUnboxingConversion(elementType, unboxedType, javaInfo)) {
            return new ProgramElement[] { enhancedFor };
        }
        final ProgramVariable valueField = unboxedType == null ? null
                : javaInfo.getAttribute("value", elementType);
        if (unboxedType != null && valueField == null) {
            return new ProgramElement[] { enhancedFor };
        }

        final TypeReference arrayTypeRef = new TypeRef(arrayType);
        final ProgramVariable arr = KeYJavaASTFactory.localVariable(services, ARR, arrayTypeRef);
        final KeYJavaType intKjt = javaInfo.getPrimitiveKeYJavaType(PrimitiveType.JAVA_INT);
        final TypeReference intType = new TypeRef(intKjt);
        final ProgramVariable idx = KeYJavaASTFactory.localVariable(services, INDEX, intType);

        final ArrayReference elementAccess = KeYJavaASTFactory.arrayFieldAccess(arr, idx);
        final Expression convertedElement;
        if (wrapper != null) {
            PrimitiveType primitive = AutoboxingTypeUtils.primitiveFor(wrapper, javaInfo);
            if (primitive == null) {
                return new ProgramElement[] { enhancedFor };
            }
            KeYJavaType primitiveType = javaInfo.getKeYJavaType(primitive);
            convertedElement = KeYJavaASTFactory.methodCall(wrapper, "valueOf",
                KeYJavaASTFactory.cast(elementAccess, primitiveType));
        } else {
            convertedElement = KeYJavaASTFactory.cast(
                KeYJavaASTFactory.attribute(elementAccess, valueField), unboxedType);
        }

        final Statement arrDecl = KeYJavaASTFactory.declare(arr, expression);
        final Statement loopVarDecl = KeYJavaASTFactory.declare(loopVariable, convertedElement);
        final Statement loopBody = KeYJavaASTFactory.block(loopVarDecl, enhancedFor.getBody());
        final ILoopInit inits = KeYJavaASTFactory.loopInitZero(intType, idx);
        final IGuard guard = KeYJavaASTFactory.lessThanArrayLengthGuard(javaInfo, idx, arr);
        final IForUpdates updates = KeYJavaASTFactory.postIncrementForUpdates(idx);
        final List<TextualJMLConstruct> specs = new ArrayList<>();
        enhancedFor.getAttachedJml().forEach(specs::add);
        final For loop = new For(enhancedFor.getPositionInfo(),
            Arrays.asList(enhancedFor.getComments()), inits, updates, guard, loopBody, specs);

        retargetSpecifications(enhancedFor, loop, idx, services);
        return new ProgramElement[] { KeYJavaASTFactory.block(arrDecl, loop) };
    }

    private static void retargetSpecifications(EnhancedFor original, For transformed,
            ProgramVariable indexVariable, Services services) {
        final var repository = services.getSpecificationRepository();
        LoopSpecification spec = repository.getLoopSpec(original);
        if (spec != null) {
            spec = spec.setLoop(transformed);
            spec = EnhancedForElimination.instantiateIndexValues(spec, indexVariable,
                Optional.empty(), services);
            repository.addLoopInvariant(spec);
        }
        final TermBuilder tb = services.getTermBuilder();
        final UnaryOperator<JTerm> replacer = term -> GenericTermReplacer.replace(term,
            tb.index()::equals, ignored -> tb.var(indexVariable), services);
        for (LoopContract contract : repository.getLoopContracts(original)) {
            LoopContract retargeted = contract.setLoop(transformed).map(replacer, services);
            repository.addLoopContract(retargeted, false);
        }
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
