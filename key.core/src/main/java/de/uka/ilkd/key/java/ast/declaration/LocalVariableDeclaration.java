/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.declaration;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.LoopInitializer;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

/**
 * Local variable declaration. taken from COMPOST and changed to achieve an immutable structure
 */

public class LocalVariableDeclaration extends VariableDeclaration implements LoopInitializer {


    /**
     * Var specs.
     */

    protected final ImmutableListArray<VariableSpecification> varSpecs;

    /**
     * Local variable declaration.
     */

    public LocalVariableDeclaration() {
        super();
        this.varSpecs = null;
    }


    /**
     * Local variable declaration.
     *
     * @param mods
     *        a modifier array.
     * @param typeRef
     *        a type reference.
     * @param vars
     *        a variable specification array.
     */
    public LocalVariableDeclaration(Modifier[] mods, TypeReference typeRef,
            VariableSpecification[] vars) {
        super(mods, typeRef, false);
        this.varSpecs = ImmutableList.asArray(vars);
    }

    /**
     * Local variable declaration which declared exactly one variable.
     *
     * @param typeRef
     *        a type reference.
     * @param var
     *        the variable specification
     */
    public LocalVariableDeclaration(TypeReference typeRef, VariableSpecification var) {
        this(ImmutableList.of(new Modifier[0]), typeRef, var);
    }


    /**
     * Local variable declaration.
     *
     * @param mods
     *        a modifier array.
     * @param typeRef
     *        a type reference.
     * @param var
     *        a variable specification .
     */
    public LocalVariableDeclaration(ImmutableList<Modifier> mods, TypeReference typeRef,
            VariableSpecification var) {
        super(mods, typeRef, false);
        this.varSpecs = ImmutableList.asArray(var);
    }

    /**
     * Local variable declaration.
     *
     * @param mods
     *        a modifier array.
     * @param typeRef
     *        a type reference.
     * @param vars
     *        a variable specification array.
     */
    public LocalVariableDeclaration(ImmutableList<Modifier> mods, TypeReference typeRef,
            VariableSpecification[] vars) {
        super(mods, typeRef, false);
        this.varSpecs = ImmutableList.asArray(vars);
    }

    public LocalVariableDeclaration(PositionInfo pi, List<Comment> comments,
            ImmutableList<Modifier> mods,
            TypeReference type, boolean parentIsInterface,
            ImmutableList<VariableSpecification> vars) {
        super(pi, comments, mods, type, parentIsInterface);
        this.varSpecs = ImmutableList.asArray(vars);
    }

    /**
     * Copies the given local variable declaration, replacing its modifiers, type, and variables
     * while preserving position, comments, and parent-interface flag.
     *
     * @param source the declaration to copy metadata from
     * @param mods the new modifiers
     * @param type the new type reference
     * @param vars the new variable specifications
     */
    public LocalVariableDeclaration(LocalVariableDeclaration source, ImmutableList<Modifier> mods,
            TypeReference type, ImmutableList<VariableSpecification> vars) {
        this(source.getPositionInfo(), List.of(source.getComments()), mods, type,
            source.parentIsInterfaceDeclaration, vars);
    }

    /**
     * Local variable declaration.
     *
     * @param children
     *        an ExtList containing the children. May include: several
     *        VariableSpecification (specifying the declared local variable), a TypeReference (as
     *        reference to the type of the declared variable), several Modifier (taken as modifiers
     *        of the declaration), a Comment
     */

    public LocalVariableDeclaration(ExtList children) {
        super(children, false);

        this.varSpecs = ImmutableList.asArray(
            children.collect(VariableSpecification.class));
    }

    /**
     * This method is identical to {@link #getVariables()}.
     */
    public ImmutableList<VariableSpecification> getVariableSpecifications() {
        return varSpecs;
    }

    /**
     * This method is identical to {@link #getVariableSpecifications()}.
     */
    public ImmutableList<VariableSpecification> getVariables() {
        return varSpecs;
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (modArray != null) {
            result += modArray.size();
        }
        if (typeReference != null) {
            result++;
        }
        if (varSpecs != null) {
            result += varSpecs.size();
        }
        return result;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @exception ArrayIndexOutOfBoundsException
     *            if <tt>index</tt> is out of bounds
     */

    public ProgramElement getChildAt(int index) {
        int len;
        if (modArray != null) {
            len = modArray.size();
            if (len > index) {
                return modArray.get(index);
            }
            index -= len;
        }
        if (typeReference != null) {
            if (index == 0) {
                return typeReference;
            }
            index--;
        }
        if (varSpecs != null) {
            return varSpecs.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Local variables are never private.
     */

    public boolean isPrivate() {
        return false;
    }

    /**
     * Local variables are never protected..
     */

    public boolean isProtected() {
        return false;
    }

    /**
     * Local variables are never "public".
     */

    public boolean isPublic() {
        return false;
    }

    /**
     * Local variables are never static.
     */

    public boolean isStatic() {
        return false;
    }

    /**
     * Local variables are never transient.
     */

    public boolean isTransient() {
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
        v.performActionOnLocalVariableDeclaration(this);
    }

}
