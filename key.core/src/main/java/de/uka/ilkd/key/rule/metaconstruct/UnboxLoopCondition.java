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
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ParenthesizedExpression;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.statement.Do;
import de.uka.ilkd.key.java.ast.statement.For;
import de.uka.ilkd.key.java.ast.statement.Guard;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.While;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.LoopContract;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

/**
 * Unboxes a wrapper condition of a loop ({@code Boolean}) to its primitive {@code value} field and
 * retargets registered loop invariants and loop contracts to the rewritten loop.
 */
@TransformerMeta(name = "#unboxLoopCondition")
public final class UnboxLoopCondition extends ProgramTransformer {

    /**
     * Creates the meta construct.
     *
     * @param loop schema variable standing for the loop
     */
    public UnboxLoopCondition(SchemaVariable loop) {
        super("#unboxLoopCondition", (ProgramSV) loop);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        return new ProgramElement[] { unboxLoopCondition(pe, services, insts) };
    }

    static ProgramElement unboxLoopCondition(ProgramElement pe, Services services,
            SVInstantiations insts) {
        if (!(pe instanceof LoopStatement loop)) {
            return pe;
        }
        Expression condition = loop.getGuardExpression();
        if (condition == null) {
            return loop;
        }
        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType conditionType =
            condition.getKeYJavaType(services, insts.getExecutionContext());
        if (conditionType == null
                || AutoboxingTypeUtils.primitiveFor(conditionType,
                    javaInfo) != PrimitiveType.JAVA_BOOLEAN) {
            return loop;
        }
        ProgramVariable value = javaInfo.getAttribute("value", conditionType);
        if (value == null) {
            return loop;
        }
        ReferencePrefix receiver = condition instanceof ReferencePrefix prefix ? prefix
                : new ParenthesizedExpression(condition);
        Expression unboxed = KeYJavaASTFactory.cast(
            KeYJavaASTFactory.attribute(receiver, value),
            javaInfo.getKeYJavaType(PrimitiveType.JAVA_BOOLEAN));
        Guard oldGuard = (Guard) loop.getGuard();
        Guard newGuard = new Guard(oldGuard.getPositionInfo(),
            Arrays.asList(oldGuard.getComments()), unboxed);
        List<TextualJMLConstruct> specs = new ArrayList<>();
        loop.getAttachedJml().forEach(specs::add);
        LoopStatement result;
        if (loop instanceof While) {
            result = new While(loop.getPositionInfo(), Arrays.asList(loop.getComments()),
                newGuard, loop.getBody(), specs);
        } else if (loop instanceof Do) {
            result = new Do(loop.getPositionInfo(), Arrays.asList(loop.getComments()),
                newGuard, loop.getBody(), specs);
        } else if (loop instanceof For forLoop) {
            result = new For(loop.getPositionInfo(), Arrays.asList(loop.getComments()),
                forLoop.getILoopInit(), forLoop.getIForUpdates(), newGuard, loop.getBody(), specs);
        } else {
            return loop;
        }
        retargetSpecifications(loop, result, services);
        return result;
    }

    private static void retargetSpecifications(LoopStatement original, LoopStatement transformed,
            Services services) {
        final var repository = services.getSpecificationRepository();
        LoopSpecification spec = repository.getLoopSpec(original);
        if (spec != null) {
            repository.addLoopInvariant(spec.setLoop(transformed));
        }
        for (LoopContract contract : repository.getLoopContracts(original)) {
            repository.addLoopContract(contract.setLoop(transformed), false);
        }
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
