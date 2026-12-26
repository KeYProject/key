/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.annotation;

import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This is the abstract class representing a Java annotation (like @Override
 * or @NonNull).
 *
 * @author Daniel Grévent
 */
@NullMarked
public abstract class Annotation extends JavaNonTerminalProgramElement {
    protected final KeYJavaType type;

    public Annotation(KeYJavaType type) {
        this.type = type;
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnAnnotation(this);
    }

    public KeYJavaType getKeyJavaType() {
        return type;
    }

    @Override
    public boolean equals(@Nullable Object o) {
        if (this == o) {
            return true;
        }
        if (!(o instanceof Annotation annot)) {
            return false;
        }
        return annot.type.equals(type) && super.equals(o);
    }
}
