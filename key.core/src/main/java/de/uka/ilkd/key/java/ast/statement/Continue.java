/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.Label;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;

/**
 * Continue.
 *
 */
public class Continue extends LabelJumpStatement {

    /**
     * Continue.
     */
    public Continue() {
        super();
    }

    /**
     * Continue.
     *
     * @param label
     *        an identifier.
     */
    public Continue(Label label) {
        super(label);
    }

    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May contain: Comments, a
     *        ProgramElementName (as label of the label jump statement)
     */
    public Continue(ExtList children) {
        super(children);
    }

    public Continue(PositionInfo pi, List<Comment> c, Label name) {
        super(pi, c, name);
    }

    /**
     * Copies the given continue statement, replacing its label while preserving position and
     * comments.
     *
     * @param source the statement to copy metadata from
     * @param name the new label
     */
    public Continue(Continue source, Label name) {
        this(source.getPositionInfo(), List.of(source.getComments()), name);
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnContinue(this);
    }
}
