/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.op;


import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.literal.Literal;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.ProgramElementName;

import org.key_project.logic.op.UpdateableOperator;
import org.key_project.logic.sort.Sort;

import org.jspecify.annotations.Nullable;

/**
 * This class represents proper program variables, which are not program constants. See the
 * description of the superclass ProgramVariable for more information.
 */
public final class LocationVariable extends ProgramVariable implements UpdateableOperator {
    private final @Nullable Literal compileTimeConstant;

    public LocationVariable(ProgramElementName name, TypeReference t, KeYJavaType containingType,
            boolean isStatic, boolean isModel, boolean isGhost, boolean isFinal) {
        this(name, t, containingType, isStatic, isModel, isGhost, isFinal, null);
    }

    public LocationVariable(ProgramElementName name, TypeReference t, KeYJavaType containingType,
            boolean isStatic, boolean isModel, boolean isGhost, boolean isFinal,
            @Nullable Literal compileTimeConstant) {
        super(name, t.getKeYJavaType().getSort(), t, containingType, isStatic, isModel, isGhost,
            isFinal);
        this.compileTimeConstant = compileTimeConstant;
    }

    public LocationVariable(ProgramElementName name, TypeReference t, KeYJavaType containingType,
            boolean isStatic, boolean isModel) {
        this(name, t, containingType, isStatic, isModel, false, false);
    }


    public LocationVariable(ProgramElementName name, TypeReference t) {
        this(name, t, null, false, false, false, false);
    }


    public LocationVariable(ProgramElementName name, TypeReference t, boolean isFinal) {
        this(name, t, null, false, false, false, isFinal);
    }

    public LocationVariable(ProgramElementName name, TypeReference t, boolean isGhost,
            boolean isFinal) {
        this(name, t, isGhost, isFinal, null);
    }

    public LocationVariable(ProgramElementName name, TypeReference t, boolean isGhost,
            boolean isFinal, @Nullable Literal compileTimeConstant) {
        super(name, t.getKeYJavaType().getSort(), t, null, false, false, isGhost, isFinal);
        this.compileTimeConstant = compileTimeConstant;
    }


    public LocationVariable(ProgramElementName name, Sort s) {
        super(name, s, null, null, false, false, false);
        this.compileTimeConstant = null;
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnLocationVariable(this);
    }

    @Override
    public @Nullable Literal getCompileTimeConstant() {
        return compileTimeConstant;
    }

    /**
     * Constructs a location variable from a program variable.
     * This should not be done manually since it is important to keep *all* modifiers.
     *
     * @param variable the variable
     * @param name the name of the variable
     * @return a new location variable
     */
    public static LocationVariable fromProgramVariable(ProgramVariable variable,
            ProgramElementName name) {
        return new LocationVariable(name, variable.getTypeReference(), variable.getContainerType(),
            variable.isStatic(), variable.isModel(), variable.isGhost(), variable.isFinal(),
            variable.getCompileTimeConstant());
    }
}
