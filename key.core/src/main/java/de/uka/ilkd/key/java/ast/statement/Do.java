/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

/**
 * Do.
 *
 */
public class Do extends LoopStatement {
    /**
     * Do.
     *
     * @param guard
     *        an expression.
     * @param body
     *        a statement.
     */
    public Do(Expression guard, Statement body, ExtList l, PositionInfo pos) {
        super(guard, body, l, pos);
    }

    /**
     * Do.
     *
     * @param guard
     *        an expression.
     * @param body
     *        a statement.
     */
    public Do(Expression guard, Statement body, PositionInfo pos) {
        super(guard, body, pos);
    }

    public Do(PositionInfo pi, List<Comment> comments, Guard guard, Statement body) {
        super(pi, comments, null, null, guard, body, ImmutableList.nil());
    }

    public Do(PositionInfo pi, List<Comment> comments, Guard guard, Statement body,
            List<TextualJMLConstruct> specs) {
        super(pi, comments, null, null, guard, body, ImmutableList.fromList(specs));
    }

    /**
     * Copies the given do-loop, replacing its guard and body while preserving position, comments,
     * and attached JML.
     *
     * @param source the loop to copy metadata from
     * @param guard the new guard
     * @param body the new body
     */
    public Do(Do source, Guard guard, Statement body) {
        super(source.getPositionInfo(), List.of(source.getComments()), null, null, guard, body,
            source.getAttachedJml());
    }

    public SourceElement getLastElement() {
        return this;
    }

    /**
     * Is checked before iteration.
     *
     * @return the boolean value.
     */
    public boolean isCheckedBeforeIteration() {
        return false;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnDo(this);
    }
}
