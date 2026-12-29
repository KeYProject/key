/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.declaration;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.util.collection.ImmutableList;


/**
 * This class is used for wrapping an enum into a standard class type.
 *
 * <p>
 * In addition the programvariables that represent enum constants are memorized. Thus this class is
 * able to have queries on the enum constants.
 *
 * @author mulbrich
 * @since 2006-12-10
 */

public class EnumClassDeclaration extends ClassDeclaration {

    /**
     * store the program variables which represent the enum constants
     */
    private final List<IProgramVariable> constants = new ArrayList<>();

    /**
     * Creates an enum class declaration with explicit typed metadata and members.
     *
     * @param pi the position information
     * @param c the comments
     * @param modArray the modifiers
     * @param name the simple name
     * @param fullName the fully qualified name
     * @param members the member declarations
     * @param parentIsInterface whether the parent is an interface
     * @param isLibrary whether this is a library type
     * @param extending the extends clause
     * @param implementing the implements clause
     * @param innerClass whether this is an inner class
     * @param localClassDeclaration whether this is a local class
     * @param anonymousClass whether this is an anonymous class
     * @param spec the attached JML constructs
     */
    public EnumClassDeclaration(PositionInfo pi, List<Comment> c,
            ImmutableList<Modifier> modArray, ProgramElementName name,
            ProgramElementName fullName, ImmutableList<MemberDeclaration> members,
            boolean parentIsInterface, boolean isLibrary, Extends extending,
            Implements implementing, boolean innerClass, boolean localClassDeclaration,
            boolean anonymousClass, ImmutableList<TextualJMLConstruct> spec) {
        super(pi, c, modArray, name, fullName, members, parentIsInterface, isLibrary, extending,
            implementing, innerClass, localClassDeclaration, anonymousClass, spec);
    }

    /*
     * find the program variable for a constant given by name.
     * find the program variable for a constant given by name.
     *
     * The "<Name>::" have to be prepended to obtain the internal name. Throw IllegalStateException
     * if name is not an attribute of this. This will never happen.
     *
     */
    private IProgramVariable findAttr(String fieldName) {
        String completeName = getFullName() + JavaDLFieldNames.SEPARATOR + fieldName;
        for (int i = 0; i < members.size(); i++) {
            if (members.get(i) instanceof FieldDeclaration fd) {
                FieldSpecification fs = fd.getFieldSpecifications().get(0);
                if (fs.getName().equals(completeName)) {
                    return fs.getProgramVariable();
                }
            }
        }
        throw new IllegalStateException(
            fieldName + " is not an attribute of " + this.getFullName());
    }

    /*
     * is pv a enum constant of THIS enum?
     */
    private boolean isLocalEnumConstant(IProgramVariable pv) {
        for (IProgramVariable cnst : constants) {
            if (cnst.equals(pv)) {
                return true;
            }
        }
        return false;
    }

    /**
     * get the index of the program variable amongst the enumconstants of THIS enum.
     *
     * @param pv
     *        PV to look up
     * @return -1 if not found, otherwise the 0-based index.
     */
    private int localIndexOf(ProgramVariable pv) {
        for (int i = 0; i < constants.size(); i++) {
            if (constants.get(i).equals(pv)) {
                return i;
            }
        }
        return -1;
    }

    /**
     * get the number of defined enum constants in this type.
     *
     * @return the number of defined enum constants in this type
     */
    public int getNumberOfConstants() {
        return constants.size();
    }

    /**
     * check whether a PV is an enum constant of any enum type.
     *
     * @param attribute
     *        ProgramVariable to check.
     * @return true iff attribute is an enum constant.
     */
    public static boolean isEnumConstant(IProgramVariable attribute) {
        KeYJavaType kjt = attribute.getKeYJavaType();
        Type type = kjt.getJavaType();
        if (type instanceof EnumClassDeclaration) {
            return ((EnumClassDeclaration) type).isLocalEnumConstant(attribute);
        } else {
            return false;
        }
    }

    // TODO DOC
    public static int indexOf(ProgramVariable attribute) {
        KeYJavaType kjt = attribute.getKeYJavaType();
        Type type = kjt.getJavaType();
        if (type instanceof EnumClassDeclaration) {
            return ((EnumClassDeclaration) type).localIndexOf(attribute);
        } else {
            return -1;
        }
    }

}
