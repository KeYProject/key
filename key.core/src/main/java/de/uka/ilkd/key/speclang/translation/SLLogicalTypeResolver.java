/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;

/**
 * Resolves specification-only type names (e.g. the sorts of JML {@code \datatype} declarations)
 * in specification type positions, such as quantifier binders (JMLTK_GAPS §28).
 * <p>
 * The names are registered by the JML datatype front-end as sort-backed {@link KeYJavaType}s;
 * such a type has no Java declaration, so the ordinary {@link SLTypeResolver} cannot resolve it.
 */
public final class SLLogicalTypeResolver extends SLExpressionResolver {

    public SLLogicalTypeResolver(JavaInfo javaInfo, SLResolverManager manager,
            KeYJavaType specInClass) {
        super(javaInfo, manager, specInClass);
    }

    @Override
    protected boolean canHandleReceiver(SLExpression receiver) {
        return receiver == null;
    }

    @Override
    protected SLExpression doResolving(SLExpression receiver, String name, SLParameters parameters)
            throws SLTranslationException {
        if (parameters != null) {
            return null;
        }
        KeYJavaType kjt = services.lookupLogicType(name);
        return kjt == null ? null : new SLExpression(kjt);
    }
}
