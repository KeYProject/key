/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import de.uka.ilkd.key.java.ast.expression.Assignment;
import de.uka.ilkd.key.java.ast.expression.BinaryAssignment;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.SuperReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;

import org.key_project.logic.SyntaxElement;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 *
 * @author Alexander Weigl
 * @version 1 (13.08.26)
 */
@NullMarked
public class JavaAstUtils {
    public static boolean isCopyAssignment(@Nullable SyntaxElement a) {
        return a instanceof Assignment<?> b
                && b.getKind() == BinaryAssignment.BinaryAssignmentKind.COPY;
    }

    /**
     * Returns whether a reference prefix is an unqualified this or super reference. Such a prefix
     * denotes the current object, which is not null. A qualified this reference {@code T.this}
     * denotes a stored enclosing instance. No assumption excludes null for it.
     *
     * @param prefix the reference prefix
     * @return true for {@code this} and {@code super}
     */
    public static boolean isUnqualifiedThisOrSuper(ReferencePrefix prefix) {
        return (prefix instanceof ThisReference || prefix instanceof SuperReference)
                && prefix.getReferencePrefix() == null;
    }
}
