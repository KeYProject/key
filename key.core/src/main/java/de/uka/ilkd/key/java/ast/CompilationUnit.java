/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast;


import java.util.List;

import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclarationContainer;
import de.uka.ilkd.key.java.visitor.Visitor;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * A node representing a single source file containing {@link TypeDeclaration}s and an optional
 * {@link PackageSpecification} and an optional set of {@link Import}s. In Java, any source file may
 * contain at most one public class type definition. This class is taken from COMPOST and changed so
 * that it can be used as an immutable class
 */

@NullMarked
public class CompilationUnit extends JavaNonTerminalProgramElement
        implements TypeDeclarationContainer, TypeScope {
    private static final Logger LOGGER = LoggerFactory.getLogger(CompilationUnit.class);

    /**
     * Package spec.
     */

    protected final @Nullable PackageSpecification packageSpec;

    /**
     * Imports.
     */

    protected final ImmutableListArray<Import> imports;

    /**
     * Type declarations.
     */
    protected final ImmutableListArray<TypeDeclaration> typeDeclarations;

    /**
     * creates a compilation unit
     *
     * @param packageSpec
     *        a PackageSpecification (pck of this CU)
     * @param imports
     *        an array of Import (all it imports)
     * @param typeDeclarations
     *        an array of TypeDeclaration (the type declared in it)
     */
    public CompilationUnit(PackageSpecification packageSpec, Import[] imports,
            TypeDeclaration[] typeDeclarations) {
        this.packageSpec = packageSpec;
        this.imports = ImmutableList.asArray(imports);
        this.typeDeclarations = ImmutableList.asArray(typeDeclarations);
    }


    /**
     * creates a compilation unit
     *
     * @param children
     *        list with the children of this unit
     */
    public CompilationUnit(ExtList children) {
        super(children);
        packageSpec = children.get(PackageSpecification.class);
        this.imports =
            ImmutableList.asArray(children.collect(Import.class));
        this.typeDeclarations =
            ImmutableList
                    .asArray(children.collect(TypeDeclaration.class));
    }

    public CompilationUnit(
            PositionInfo pi, List<Comment> c,
            @Nullable PackageSpecification accepto, ImmutableList<Import> map,
            ImmutableList<TypeDeclaration> map1) {
        super(pi, c);
        this.packageSpec = accepto;
        this.imports = ImmutableList.asArray(map);
        this.typeDeclarations = ImmutableList.asArray(map1);
    }


    public SourceElement getFirstElement() {
        return (getChildCount() > 0) ? getChildAt(0).getFirstElement() : this;
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (getChildCount() > 0) ? getChildAt(0).getFirstElementIncludingBlocks() : this;
    }

    public SourceElement getLastElement() {
        return typeDeclarations.get(typeDeclarations.size() - 1);
    }

    /**
     * Get name of the unit. The name is empty if no data location is set; otherwise, the name of
     * the current data location is returned.
     *
     * @return the name of this compilation unit.
     *
     */
    public String getName() {
        return ""; // (location == null) ? "" : location.toString();
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (packageSpec != null) {
            result++;
        }
        if (imports != null) {
            result += imports.size();
        }
        if (typeDeclarations != null) {
            result += typeDeclarations.size();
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
        if (packageSpec != null) {
            if (index == 0) {
                return packageSpec;
            }
            index--;
        }
        if (imports != null) {
            len = imports.size();
            if (len > index) {
                return imports.get(index);
            }
            index -= len;
        }
        if (typeDeclarations != null) {
            return typeDeclarations.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get imports.
     *
     * @return the wrapped import array.
     */

    public ImmutableList<Import> getImports() {
        return imports;
    }


    /**
     * Get package specification.
     *
     * @return the package specification.
     */

    public @Nullable PackageSpecification getPackageSpecification() {
        return packageSpec;
    }


    /**
     * Get the number of type declarations in this container.
     *
     * @return the number of type declarations.
     */

    public int getTypeDeclarationCount() {
        return (typeDeclarations != null) ? typeDeclarations.size() : 0;
    }

    /*
     * Return the type declaration at the specified index in this node's "virtual" type declaration
     * array.
     *
     * @param index an index for a type declaration.
     *
     * @return the type declaration with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */

    public TypeDeclaration getTypeDeclarationAt(int index) {
        if (typeDeclarations != null) {
            return typeDeclarations.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get declarations.
     *
     * @return the wrapped array of type declarations .
     */
    public ImmutableList<TypeDeclaration> getDeclarations() {
        return typeDeclarations;
    }

    /**
     * Gets the primary type declaration of the compilation unit. The primary declaration is the
     * first declaration of the unit, or the single public declaration. If there is no unambiguous
     * primary declaration, this method returns <CODE>null</CODE>.
     */

    public @Nullable TypeDeclaration getPrimaryTypeDeclaration() {
        TypeDeclaration res = null;
        int s = typeDeclarations.size();
        for (int i = 0; i < s; i += 1) {
            TypeDeclaration t = typeDeclarations.get(i);
            if (t.isPublic()) {
                if (res == null || !res.isPublic()) {
                    res = t;
                } else {
                    res = null;
                    break;
                }
            } else {
                if (res == null) {
                    res = t;
                }
            }
        }
        return res;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnCompilationUnit(this);
    }


}
