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
import de.uka.ilkd.key.java.ast.statement.For;
import de.uka.ilkd.key.java.ast.statement.Guard;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

/**
 * Unboxes a wrapper condition of a {@code for} loop ({@code Boolean}) to its primitive
 * {@code value} field before loop lowering.
 */
@TransformerMeta(name = "#unboxForCondition")
public final class UnboxForCondition extends ProgramTransformer {

    /**
     * Creates the meta construct.
     *
     * @param forLoop schema variable standing for the for loop
     */
    public UnboxForCondition(SchemaVariable forLoop) {
        super("#unboxForCondition", (ProgramSV) forLoop);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        if (!(pe instanceof For forLoop)) {
            return new ProgramElement[] { pe };
        }
        Expression condition = forLoop.getGuardExpression();
        if (condition == null) {
            return new ProgramElement[] { forLoop };
        }
        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType conditionType =
            condition.getKeYJavaType(services, insts.getExecutionContext());
        if (AutoboxingTypeUtils.primitiveFor(conditionType,
            javaInfo) != PrimitiveType.JAVA_BOOLEAN) {
            return new ProgramElement[] { forLoop };
        }
        ProgramVariable value = javaInfo.getAttribute("value", conditionType);
        if (value == null) {
            return new ProgramElement[] { forLoop };
        }
        ReferencePrefix receiver = condition instanceof ReferencePrefix prefix ? prefix
                : new ParenthesizedExpression(condition);
        Expression unboxed = KeYJavaASTFactory.cast(
            KeYJavaASTFactory.attribute(receiver, value),
            javaInfo.getKeYJavaType(PrimitiveType.JAVA_BOOLEAN));
        Guard oldGuard = (Guard) forLoop.getGuard();
        Guard newGuard = new Guard(oldGuard.getPositionInfo(),
            Arrays.asList(oldGuard.getComments()), unboxed);
        List<TextualJMLConstruct> specs = new ArrayList<>();
        forLoop.getAttachedJml().forEach(specs::add);
        For result = new For(forLoop.getPositionInfo(), Arrays.asList(forLoop.getComments()),
            forLoop.getILoopInit(), forLoop.getIForUpdates(), newGuard, forLoop.getBody(), specs);
        return new ProgramElement[] { result };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
