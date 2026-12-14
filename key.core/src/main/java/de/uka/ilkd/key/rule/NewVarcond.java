/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;


import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;

import org.key_project.logic.op.sv.SchemaVariable;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * variable condition used if a new variable is introduced
 */
@NullMarked
// EISOP: this legacy code path carries null in slots declared non-null
@SuppressWarnings("override.return.invalid")
public class NewVarcond implements org.key_project.prover.rules.conditions.NewVarcond {

    private final SchemaVariable sv;
    private final @Nullable SchemaVariable peerSV;
    private final @Nullable KeYJavaType type;

    /*
     * @param sv the SchemaVariable representing a new variable.
     *
     * @param peerSV a SchemaVariable defining the type of the new variable.
     */
    public NewVarcond(SchemaVariable sv, SchemaVariable peerSV) {
        assert sv != null;
        assert peerSV != null;
        this.sv = sv;
        this.peerSV = peerSV;
        this.type = null;
    }

    public NewVarcond(SchemaVariable sv, KeYJavaType type) {
        assert sv != null;
        assert type != null;
        this.sv = sv;
        this.peerSV = null;
        this.type = type;
    }

    public boolean isDefinedByType() {
        return peerSV == null;
    }


    public SchemaVariable getSchemaVariable() {
        return sv;
    }


    /**
     * The peer schema variable is {@code null} whenever the type-based constructor was used; the
     * interface {@link org.key_project.prover.rules.conditions.NewVarcond} declares a non-null
     * result, so the difference is suppressed with a scoped key. Callers (e.g.
     * {@code VariableNamer}, {@code LogicPrinter}) handle the nullable result.
     */
    @SuppressWarnings("NullAway")
    public @Nullable SchemaVariable getPeerSchemaVariable() {
        return peerSV;
    }


    public @Nullable KeYJavaType getType() {
        return type;
    }


    public @Nullable Object getTypeDefiningObject() {
        return type != null ? type : peerSV;
    }


    @Override
    public String toString() {
        if (type != null) {
            return "\\new(" + sv + ", " + type + ")";
        }
        // \new(sv, \typeof(peer)) is not accepted by the parser; the corresponding
        // surface syntax is \newTypeOf(sv, peer).
        return "\\newTypeOf(" + sv + ", " + peerSV + ")";
    }
}
