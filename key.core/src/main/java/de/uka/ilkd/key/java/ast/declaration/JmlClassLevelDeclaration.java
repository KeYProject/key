/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.declaration;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.collection.ImmutableList;

/**
 * KeY AST counterpart of a class-level JML specification declaration (invariant, initially
 * clause, axiom, represents or accessible clause).
 *
 * @author wadoon
 */
public final class JmlClassLevelDeclaration extends JavaDeclaration
        implements MemberDeclaration {

    private final com.github.javaparser.ast.jml.body.JmlClassLevelDeclaration<?> jmlDeclaration;

    /**
     * Creates a new declaration.
     *
     * @param pi the source position
     * @param comments the comments
     * @param modifiers the modifiers
     * @param jmlDeclaration the JMLtk declaration carrying the specification
     */
    public JmlClassLevelDeclaration(PositionInfo pi, List<Comment> comments,
            ImmutableList<Modifier> modifiers,
            com.github.javaparser.ast.jml.body.JmlClassLevelDeclaration<?> jmlDeclaration) {
        super(pi, comments, modifiers);
        this.jmlDeclaration = jmlDeclaration;
    }

    /**
     * Returns the JMLtk declaration carrying the specification.
     *
     * @return the JMLtk declaration
     */
    public com.github.javaparser.ast.jml.body.JmlClassLevelDeclaration<?> getJmlDeclaration() {
        return jmlDeclaration;
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnJmlClassLevelDeclaration(this);
    }

    @Override
    public int getChildCount() {
        return modArray.size();
    }

    @Override
    public ProgramElement getChildAt(int index) {
        if (index < modArray.size()) {
            return modArray.get(index);
        }
        throw new IndexOutOfBoundsException("JML class-level declaration has no more children");
    }

    @Override
    public boolean isPrivate() {
        return super.isPrivate();
    }

    @Override
    public boolean isProtected() {
        return super.isProtected();
    }

    @Override
    public boolean isPublic() {
        return super.isPublic();
    }

    @Override
    public boolean isStatic() {
        return super.isStatic();
    }

    @Override
    public boolean isStrictFp() {
        return super.isStrictFp();
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (!(o instanceof JmlClassLevelDeclaration other) || !super.equals(o)) {
            return false;
        }
        return jmlDeclaration == other.jmlDeclaration;
    }

    @Override
    protected int computeHashCode() {
        return 0x01000193 * super.computeHashCode() + System.identityHashCode(jmlDeclaration);
    }
}
