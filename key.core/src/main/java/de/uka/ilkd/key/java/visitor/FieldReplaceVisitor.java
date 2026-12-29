/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.reference.ArrayLengthReference;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.pp.PrettyPrinter;

import org.key_project.util.collection.ImmutableList;

/**
 * Replaces field references o.a by methodcalls o._a(). This is needed for unit test generation.
 */
public class FieldReplaceVisitor extends CreatingASTVisitor {

    private ProgramElement result = null;

    // private KeYJavaType containingKJT=null

    public FieldReplaceVisitor(final ProgramElement pe, final Services services) {
        super(pe, true, services);
    }

    /** starts the walker */
    @Override
    public void start() {
        stack.push(new ChangeFrame(root(), root().getPositionInfo()));
        walk(root());
        result = firstResult();
    }

    public ProgramElement result() {
        return result;
    }

    @Override
    public void performActionOnFieldReference(final FieldReference x) {
        ChangeFrame frame = stack.peek();
        if (!frame.isChanged()) {
            doDefaultAction(x);
            return;
        }
        int idx = 0;
        ReferencePrefix prefix =
            x.getReferencePrefix() != null ? child(frame, idx++, ReferencePrefix.class) : null;
        ProgramElement variableChild = child(frame, idx, ProgramElement.class);
        if (prefix != null) {
            if (variableChild instanceof ProgramVariable field) {
                final String shortName = field.getProgramElementName().getProgramName();
                if ("length".equals(shortName)) {
                    addChild(new ArrayLengthReference(x.getPositionInfo(), commentsOf(x), prefix));
                } else {
                    String typeName = field.getKeYJavaType().getName();
                    typeName = PrettyPrinter.getTypeNameForAccessMethods(typeName);
                    addChild(new MethodReference(ImmutableList.of(),
                        new ProgramElementName("_" + shortName + typeName), prefix));
                }
            }
        } else if (variableChild instanceof ProgramVariable field) {
            String typeName = field.getKeYJavaType().getName();
            typeName = PrettyPrinter.getTypeNameForAccessMethods(typeName);
            addChild(new MethodReference(ImmutableList.of(),
                new ProgramElementName("_" + field.getProgramElementName().getProgramName()
                    + typeName),
                null));
        }
        changed();
    }
}
