/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.EnumClassDeclaration;
import de.uka.ilkd.key.rule.VariableConditionAdapter;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * This variable condition checks if a type is an enum type.
 *
 * @deprecated As of 2025, this varcond is no longer needed, its functionality is currently
 *             handled by {@link EnumConstantCondition} that checks type and constant field in one
 *             varcond.
 *             Should be removed soon.
 *
 * @author mulbrich
 * @since 2006-12-14
 */
@Deprecated
public final class EnumTypeCondition extends VariableConditionAdapter {
    private static final Logger LOGGER = LoggerFactory.getLogger(EnumTypeCondition.class);

    private final TypeResolver resolver;
    private final boolean negated;

    /**
     * creates a condition that checks if a type is a EnumDeclaration
     *
     * @param resolver the type resolver to be checked
     * @param negated should the result be negated
     */
    public EnumTypeCondition(TypeResolver resolver, boolean negated) {
        this.resolver = resolver;
        this.negated = negated;
    }


    @Override
    public boolean check(SchemaVariable var, SyntaxElement candidate, SVInstantiations svInst,
            Services services) {

        if (!resolver.isComplete(var, candidate, svInst, services)) {
            // not yet complete
            LOGGER.warn("{} not complete", resolver);
            return true;
        } else {
            // complete
            Sort sort = resolver.resolveSort(var, candidate, svInst, services);
            KeYJavaType kjt = services.getJavaInfo().getKeYJavaType(sort);
            return kjt.getJavaType() instanceof EnumClassDeclaration;
        }
    }


    @Override
    public String toString() {
        return (negated ? "\\not" : "") + "\\isEnumType(" + resolver + ")";
    }
}
