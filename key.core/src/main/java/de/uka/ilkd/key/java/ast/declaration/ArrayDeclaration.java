/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.declaration;

import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.*;
import de.uka.ilkd.key.java.ast.expression.literal.NullLiteral;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

/**
 * KeY used to model arrays using only the {@link ArrayType}. As
 * the only attribute of an array has been the length attribute, it has been handled in a different
 * way than members of usual classes. As we need some implicit fields for array creation and
 * initialisation, the special handling of arrays is not any longer practicable. So, this class
 * introduce a 'virtual' declaration for array types containing all required members. Please not the
 * array fields accessed by an index are not included, so arrays of different lengths with same base
 * type belong to the same array declaration. Attention: In contrast to the other type declaration,
 * array declarations may be added at runtime.
 */

public class ArrayDeclaration extends TypeDeclaration implements ArrayType {


    /**
     * reference to the type the elements of this array must subclass
     */
    private final TypeReference baseType;

    /**
     * dimension of the array
     */
    private final int dim;

    private final KeYJavaType superType;

    private ArrayDeclaration(ExtList children, TypeReference baseType, ProgramElementName name,
            KeYJavaType superType) {
        super(addLength(children, superType), name, name, false);
        assert name != null;
        this.baseType = baseType;
        this.dim = dimension();
        this.superType = superType;
    }

    private static ExtList addLength(ExtList children, KeYJavaType superType) {
        children.add(((SuperArrayDeclaration) superType.getJavaType()).length());
        return children;
    }

    /**
     * Creates an array declaration with explicit typed members. The implicit length field of the
     * super array declaration is appended to the members automatically.
     *
     * @param pi the position information
     * @param comments the comments
     * @param mods the modifiers
     * @param name the simple name
     * @param fullName the fully qualified name
     * @param members the explicit members, without the implicit length field
     * @param parentIsInterfaceDeclaration whether the parent is an interface declaration
     * @param isLibrary whether this represents a library type
     * @param attachedJml the attached JML constructs
     * @param baseType the element type reference
     * @param superType the super array type
     */
    public ArrayDeclaration(PositionInfo pi, List<Comment> comments, ImmutableList<Modifier> mods,
            ProgramElementName name, ProgramElementName fullName,
            ImmutableList<MemberDeclaration> members, boolean parentIsInterfaceDeclaration,
            boolean isLibrary, ImmutableList<TextualJMLConstruct> attachedJml,
            TypeReference baseType, KeYJavaType superType) {
        super(pi, comments, mods, name, fullName,
            members.append(((SuperArrayDeclaration) superType.getJavaType()).length()),
            parentIsInterfaceDeclaration, isLibrary, attachedJml);
        assert name != null;
        this.baseType = baseType;
        this.dim = dimension();
        this.superType = superType;
    }

    /**
     * ArrayDeclaration
     *
     * @param children
     *        an ExtList with the basetype and member declarations of this type
     */
    public ArrayDeclaration(ExtList children, TypeReference baseType, KeYJavaType superType) {
        this(children, baseType, createName(baseType), superType);
    }

    /**
     * Creates an array declaration with explicit typed members.
     *
     * @param members the explicit members, without the implicit length field
     * @param baseType the element type reference
     * @param superType the super array type
     */
    public ArrayDeclaration(ImmutableList<MemberDeclaration> members, TypeReference baseType,
            KeYJavaType superType) {
        this(PositionInfo.UNDEFINED, List.of(), ImmutableList.of(), createName(baseType),
            createName(baseType), members, false, false, ImmutableList.nil(), baseType, superType);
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
        if (name != null) {
            result++;
        }
        if (baseType != null) {
            result++;
        }
        if (members != null) {
            result += members.size();
        }
        return result;
    }

    public FieldDeclaration length() {
        return ((SuperArrayDeclaration) superType.getJavaType()).length();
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
        if (name != null) {
            if (index == 0) {
                return name;
            }
            index--;
        }
        if (baseType != null) {
            if (index == 0) {
                return baseType;
            }
            index--;
        }
        if (members != null) {
            return members.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get the element/base type.
     *
     * @return refernce to the base type .
     */
    public TypeReference getBaseType() {
        return baseType;
    }

    /**
     * Arrays are never strictfp.
     */
    public boolean isStrictFp() {
        return false;
    }

    /**
     * Arrays are never transient.
     */
    public boolean isTransient() {
        return false;
    }

    /**
     * Arrays are never volatile.
     */
    public boolean isVolatile() {
        return false;
    }

    /**
     * Arrays are never interfaces (but may have interface types as element types)
     */
    public boolean isInterface() {
        return false;
    }

    /**
     * return the dimension of this array
     */
    public int getDimension() {
        return dim;
    }

    /**
     * returns the default value of the given type according to JLS Sect. 4.5.5
     *
     * @return the default value of the given type according to JLS Sect. 4.5.5
     */
    public NullLiteral getDefaultValue() {
        return NullLiteral.NULL;
    }

    /**
     * computes the dimension of this array
     */
    private int dimension() {
        Type javaType = baseType.getKeYJavaType().getJavaType();
        if (javaType instanceof ArrayType) {
            return 1 + ((ArrayType) javaType).getDimension();
        } else {
            return 1;
        }
    }

    public static ProgramElementName createName(TypeReference basetype) {

        Type javaBasetype = basetype.getKeYJavaType().getJavaType();

        if (javaBasetype == null) {
            // entered only if base type is class type
            return new ProgramElementName("[L" + basetype.getName());

        }
        if (javaBasetype instanceof ArrayDeclaration) {
            return new ProgramElementName("[" + javaBasetype.getFullName());
        } else if (javaBasetype instanceof TypeDeclaration) {
            return new ProgramElementName("[L" + javaBasetype.getFullName());
        } else if (javaBasetype instanceof PrimitiveType) {
            return ((PrimitiveType) javaBasetype).getArrayElementName();
        }
        assert false;
        return null;
    }


    public String getAlternativeNameRepresentation() {
        final StringBuilder alt = new StringBuilder();
        Type baseType = this.baseType.getKeYJavaType().getJavaType();

        if (baseType instanceof ArrayType) {
            alt.append(((ArrayType) baseType).getAlternativeNameRepresentation());
        } else {
            if (baseType instanceof ClassType) {
                alt.append(baseType.getFullName());
            } else {
                alt.append(baseType.getName());
            }
        }
        alt.append("[]");
        return alt.toString();
    }


    /**
     * returns the local declared supertypes
     */
    public ImmutableList<KeYJavaType> getSupertypes() {
        return ImmutableList.<KeYJavaType>nil().append(superType);
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnArrayDeclaration(this);
    }

    /**
     * toString
     */
    public String toString() {
        return name.toString().intern();
    }

}
