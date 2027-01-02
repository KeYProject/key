/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;


import java.util.Objects;

import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This class represents the translation of an expression of an arbitrary specification language,
 * which in the KeY world is either a term or a type.
 */
@NullMarked
public final class SLExpression {
    private final @Nullable JTerm term;
    private final @Nullable KeYJavaType type;
    private final boolean isTerm;


    public SLExpression(@NonNull JTerm term, @Nullable KeYJavaType type, boolean isTerm) {
        // the sort check short-circuits on ANY, so a type is only required when the term has a
        // concrete sort -- exactly the contract main had before the annotations were added
        if (term.sort() != JavaDLTheory.ANY
                && term.sort() != Objects.requireNonNull(type, "no operand type").getSort()) {
            throw new IllegalArgumentException(
                String.format("term has sort: %s; type has sort: %s", term.sort(), type.getSort()));
        }
        this.term = term;
        this.type = type;
        this.isTerm = isTerm;
    }

    public SLExpression(@NonNull JTerm term, @Nullable KeYJavaType type) {
        this(term, type, true);
    }


    /**
     * USE WITH CARE! Term-SLExpressions should have a type!
     */
    public SLExpression(@NonNull JTerm term) {
        this.term = term;
        this.type = null;
        this.isTerm = true;
    }


    public SLExpression(@NonNull KeYJavaType type) {
        this.term = null;
        this.type = type;
        this.isTerm = false;
    }


    public boolean isTerm() {
        return isTerm;
    }


    public boolean isType() {
        return !isTerm;
    }


    public @Nullable JTerm getTerm() {
        return term;
    }


    public @Nullable KeYJavaType getType() {
        return type;
    }


    @Override
    public String toString() {
        if (isTerm()) {
            return term + "(type: " + type + ")";
        } else {
            return Objects.requireNonNull(type, "no type").toString();
        }
    }
}
