/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.abstraction;

import org.key_project.util.ExtList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * Default constructor of class types.
 *
 * @deprecated is actually never used
 */
@Deprecated
public class DefaultConstructor implements Constructor {

    protected final @Nullable String name;
    protected final boolean parentIsPublic;


    // ???use ProgramElementName instead of name?????
    public DefaultConstructor(@NonNull ExtList children) {
        name = children.get(String.class);
        parentIsPublic = children.get(Boolean.class);
    }

    /**
     * Create a new default constructor for the given class type. The name of the constructor is set
     * appropriately.
     *
     * @param name of the Constructor
     * @param parentIsPublic is set true iff the parent is declared public.
     */
    @Deprecated
    public DefaultConstructor(String name, boolean parentIsPublic) {
        this.parentIsPublic = parentIsPublic;
        this.name = name;
    }

    /**
     * Checks if this member is final.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isFinal() {
        return false;
    }

    /**
     * Checks if this member is static.
     *
     * @return <CODE>true</CODE>.
     */
    public boolean isStatic() {
        return true;
    }

    /**
     * Checks if this member is private.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isPrivate() {
        return false;
    }

    /**
     * Checks if this member is protected.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isProtected() {
        return false;
    }

    /**
     * Checks if this member is public.
     *
     * @return <CODE>true</CODE>, if the containing class type is public, <CODE>false</CODE>
     *         otherwise.
     */
    public boolean isPublic() {
        return parentIsPublic;
        // else, it is package visible
    }

    /**
     * Checks if this member is protected.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isStrictFp() {
        return false;
    }

    /**
     * Checks if this member is abstract.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isAbstract() {
        return false;
    }

    /**
     * Checks if this member is native.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isNative() {
        return false;
    }

    /**
     * Checks if this member is synchronized.
     *
     * @return <CODE>false</CODE>.
     */
    public boolean isSynchronized() {
        return false;
    }

    /**
     * TO BE IMPLEMENTED Returns the signature of this constructor.
     *
     * @return the signature of this constructor.
     */
    public Type @NonNull [] getSignature() {
        return new Type[0];
    }

    /**
     * Returns the return type of this method.
     *
     * @return the return type of this method.
     */
    public @Nullable Type getReturnType() {
        return null;
    }

    /**
     * Returns the (empty) exception list of this constructor.
     *
     * @return the (empty) exception list of this constructor.
     */
    public ClassType @NonNull [] getExceptions() {
        return new ClassType[0];
    }

    /**
     * TO BE IMPLEMENTED Returns the package this element is defined in.
     *
     * @return the package of this element.
     */
    public @Nullable Package getPackage() {
        return null;
    }

    /**
     * TO BE IMPLEMENTED Returns the (empty) list of class types locally defined within this
     * container.
     *
     * @return a list of contained class types.
     */
    public ClassType @NonNull [] getTypes() {
        return new ClassType[0];
    }

    /**
     * Returns the name of this element.
     *
     * @return the name of this element.
     */
    public @NonNull String getName() {
        return name;
    }

    /**
     * Returns the name of this element.
     *
     * @return the name of this element.
     */
    public @Nullable String getFullName() {
        return name;
    }
}
