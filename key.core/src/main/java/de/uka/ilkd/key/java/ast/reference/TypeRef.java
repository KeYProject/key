/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;



import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.annotation.Annotation;
import de.uka.ilkd.key.logic.ProgramElementName;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;

public class TypeRef extends TypeReferenceImp {

    private final KeYJavaType kjt;

    /**
     * creates a type reference for the given KeYJavaType with dimension 0 and creates a suitable
     * package reference prefix from the KeYJavaType. If this is not desired use the constructor
     * TypeRef(ProgramElementName, ImmutableList<Annotation>, int, ReferencePrefix, KeYJavaType)
     * and take null as last argument.
     */
    public TypeRef(@NonNull KeYJavaType kjt) {
        this(kjt, ImmutableList.of(), 0);
    }

    /**
     * creates a type reference for the given KeYJavaType and the given dimension and creates a
     * suitable package reference prefix from the KeYJavaType. If this is not desired use the
     * constructor TypeRef(ProgramElementName, ImmutableList<Annotation>, int, ReferencePrefix,
     * KeYJavaType) and take null as last argument.
     */
    public TypeRef(@NonNull KeYJavaType kjt, ImmutableList<Annotation> annotations,
            int dim) {
        super(new ProgramElementName(kjt.getName()), annotations, dim, kjt.createPackagePrefix());
        this.kjt = kjt;
    }


    public TypeRef(ExtList children, KeYJavaType kjt, int dim) {
        super(children, dim);
        this.kjt = kjt;
    }

    public TypeRef(ProgramElementName name, ImmutableList<Annotation> annotations,
            int dimension, ReferencePrefix prefix,
            KeYJavaType kjt) {
        super(name, annotations, dimension, prefix);
        this.kjt = kjt;
    }

    /**
     * Creates a type reference with explicit metadata.
     *
     * @param pi the position information
     * @param comments the comments
     * @param name the type name
     * @param annotations the annotations
     * @param dimension the array dimension
     * @param prefix the package prefix
     * @param kjt the KeY Java type
     */
    public TypeRef(PositionInfo pi, List<Comment> comments, ProgramElementName name,
            ImmutableList<Annotation> annotations, int dimension, ReferencePrefix prefix,
            KeYJavaType kjt) {
        super(pi, comments, name, annotations, dimension, prefix);
        this.kjt = kjt;
    }

    /**
     * Copies the given type reference, replacing its name, annotations, dimension, and prefix
     * while preserving position, comments, and KeY Java type.
     *
     * @param source the reference to copy metadata from
     * @param name the new name
     * @param annotations the new annotations
     * @param dimension the new dimension
     * @param prefix the new prefix
     */
    public TypeRef(TypeRef source, ProgramElementName name, ImmutableList<Annotation> annotations,
            int dimension, ReferencePrefix prefix) {
        this(source.getPositionInfo(), List.of(source.getComments()), name, annotations, dimension,
            prefix, source.getKeYJavaType());
    }

    public KeYJavaType getKeYJavaType() {
        return kjt;
    }

    /**
     * the KeYJavaType must eb part of the equality comparison to
     * ensure that the correct modalities are returned when looking up in the
     * cache.
     *
     * @param obj the Object to compare with
     * @return true if and only if both type references refer to the same type
     */
    public boolean equals(Object obj) {
        if (obj == this)
            return true;
        if (obj instanceof TypeRef tr) {
            return Objects.equals(kjt, tr.kjt) && super.equals(obj);
        }
        return false;
    }
}
