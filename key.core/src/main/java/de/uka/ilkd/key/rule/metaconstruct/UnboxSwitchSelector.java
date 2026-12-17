/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.Arrays;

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
import de.uka.ilkd.key.java.ast.statement.Switch;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

/**
 * Unboxes a wrapper switch selector ({@code Byte}, {@code Short}, {@code Character} or
 * {@code Integer}) to its primitive {@code value} field so the generic switch lowering sees a
 * primitive selector.
 */
@TransformerMeta(name = "#unboxSwitchSelector")
public final class UnboxSwitchSelector extends ProgramTransformer {

    /**
     * Creates the meta construct.
     *
     * @param switchStatement schema variable standing for the switch statement
     */
    public UnboxSwitchSelector(SchemaVariable switchStatement) {
        super("#unboxSwitchSelector", (ProgramSV) switchStatement);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {
        if (!(pe instanceof Switch switchStatement)) {
            return new ProgramElement[] { pe };
        }
        Expression selector = switchStatement.getExpression();
        if (selector == null) {
            return new ProgramElement[] { switchStatement };
        }
        KeYJavaType selectorType =
            selector.getKeYJavaType(services, insts.getExecutionContext());
        JavaInfo javaInfo = services.getJavaInfo();
        PrimitiveType primitive = AutoboxingTypeUtils.primitiveFor(selectorType, javaInfo);
        if (primitive == null) {
            return new ProgramElement[] { switchStatement };
        }
        ProgramVariable value = javaInfo.getAttribute("value", selectorType);
        if (value == null) {
            return new ProgramElement[] { switchStatement };
        }
        ReferencePrefix receiver = selector instanceof ReferencePrefix prefix ? prefix
                : new ParenthesizedExpression(selector);
        Expression unboxed = KeYJavaASTFactory.cast(
            KeYJavaASTFactory.attribute(receiver, value),
            javaInfo.getKeYJavaType(primitive));
        Switch result = new Switch(switchStatement.getPositionInfo(),
            Arrays.asList(switchStatement.getComments()), unboxed,
            switchStatement.getBranchList());
        return new ProgramElement[] { result };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
