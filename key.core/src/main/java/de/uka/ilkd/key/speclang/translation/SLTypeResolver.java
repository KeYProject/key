/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;


import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Resolves types occurring explicitly in specification expressions (e.g. as part of a static method
 * call MyClass.m()).
 */
@NullMarked
public final class SLTypeResolver extends SLExpressionResolver {

    public SLTypeResolver(JavaInfo javaInfo, SLResolverManager manager,
            @Nullable KeYJavaType specInClass) {
        super(javaInfo, manager, specInClass);
    }


    @Override
    protected boolean canHandleReceiver(@Nullable SLExpression receiver) {
        return true;
    }


    @Override
    protected @Nullable SLExpression doResolving(@Nullable SLExpression receiver, String name,
            @Nullable SLParameters parameters)
            throws SLTranslationException {
        KeYJavaType type = null;
        try {
            type = javaInfo.getTypeByClassName(name, specInClass, manager.getSourceName());
        } catch (RuntimeException e) {
            // the name denotes no type
        }
        return type == null ? null : new SLExpression(type);
    }
}
