/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.op.ProgramVariable;

/**
 * Resolves types occurring explicitly in specification expressions (e.g. as part of a static method
 * call MyClass.m()).
 */
public final class SLTypeResolver extends SLExpressionResolver {

    public SLTypeResolver(JavaInfo javaInfo, SLResolverManager manager, KeYJavaType specInClass) {
        super(javaInfo, manager, specInClass);
    }


    @Override
    protected boolean canHandleReceiver(SLExpression receiver) {
        return true;
    }


    @Override
    protected SLExpression doResolving(SLExpression receiver, String name, SLParameters parameters)
            throws SLTranslationException {
        KeYJavaType type = null;
        try {
            type = javaInfo.getTypeByClassName(name, specInClass);
        } catch (RuntimeException e) {
            // the name denotes no type
        }
        if (type != null) {
            return new SLExpression(type);
        }
        try {
            if (receiver != null) {
                KeYJavaType containingType = receiver.getType();
                while (true) {
                    String typeName = containingType.getSort().name().toString();
                    if (typeName.substring(typeName.lastIndexOf('.') + 1).equals(name)) {
                        return new SLExpression(containingType);
                    }
                    ProgramVariable et = javaInfo.getAttribute(
                        PipelineConstants.IMPLICIT_ENCLOSING_THIS, containingType);
                    if (et != null) {
                        containingType = et.getKeYJavaType();
                    } else {
                        break;
                    }
                }
            }
        } catch (RuntimeException ex) {
        }
        // Type not found
        return null;
    }
}
