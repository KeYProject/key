/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.declaration;

import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.*;
import de.uka.ilkd.key.java.ast.abstraction.Package;
import de.uka.ilkd.key.java.ast.expression.literal.NullLiteral;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.speclang.jml.JMLInfoExtractor;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.njml.SpecMathMode;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Type declaration. taken from COMPOST and changed to achieve an immutable structure
 */
@NullMarked
public abstract class TypeDeclaration extends JavaDeclaration
        implements NamedProgramElement, MemberDeclaration,
        TypeDeclarationContainer, ClassType, VariableScope, TypeScope {

    private static final Logger LOGGER = LoggerFactory.getLogger(TypeDeclaration.class);

    protected final @Nullable ProgramElementName name;

    protected final @Nullable ProgramElementName fullName;

    protected final ImmutableListArray<MemberDeclaration> members;

    protected final boolean parentIsInterfaceDeclaration;

    protected final boolean isLibrary;

    /**
     * JML modifiers of a type
     *
     * @param strictlyPure strictly pure
     * @param pure pure
     * @param nullableByDefault nullable by default
     * @param specMathMode spec math mode
     */
    public record JMLModifiers(boolean strictlyPure, boolean pure, boolean nullableByDefault,
            // no JML spec math modifier means an absent (null) mode
            @Nullable SpecMathMode specMathMode) {
    }

    protected final JMLModifiers jmlModifiers;

    /**
     * Constructs a type declaration.
     * <p>
     * The {@link JMLInfoExtractor#parseClass} call operates on {@code this} while the receiver is
     * still under initialization (EISOP initialization check); safe here because the JML modifiers
     * only depend on the fields assigned in the previous lines of this constructor, suppressed
     * with a scoped key.
     */
    @SuppressWarnings("nullness:argument.type.incompatible")
    public TypeDeclaration(
            @Nullable PositionInfo pi, @Nullable List<Comment> comments,
            @NonNull ImmutableList<Modifier> modArray,
            @Nullable ProgramElementName name, @Nullable ProgramElementName fullName,
            @Nullable ImmutableList<MemberDeclaration> members,
            boolean parentIsInterfaceDeclaration,
            boolean isLibrary, ImmutableList<TextualJMLConstruct> jmlAttachments) {
        super(pi, comments, modArray, jmlAttachments);
        this.name = name;
        this.fullName = fullName;
        this.members = members == null ? ImmutableList.asArray() : ImmutableList.asArray(members);
        this.parentIsInterfaceDeclaration = parentIsInterfaceDeclaration;
        this.isLibrary = isLibrary;
        this.jmlModifiers = JMLInfoExtractor.parseClass(this);
    }

    @Deprecated
    // The deprecated no-arg constructor deliberately leaves the name/fullName/members
    // fields unset (null): it builds an "empty" declaration stub whose consumers are all
    // null-guarded (getName/getFullName/getAllFields/getTypeDeclarationCount/...). The
    // null assignments violate the @NonNull field contracts, and the JMLInfoExtractor.parseClass
    // call operates on {@code this} while the receiver is still under initialization, so both
    // are checked with scoped keys here.
    @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible",
        "nullness:argument.type.incompatible" })
    public TypeDeclaration() {
        this.name = null;
        this.fullName = null;
        this.members = null;
        this.parentIsInterfaceDeclaration = false;
        this.isLibrary = false;
        this.jmlModifiers = JMLInfoExtractor.parseClass(this);
    }

    /**
     * Type declaration.
     *
     * @param mods a modifier array.
     * @param name ProgramElementName of the type
     * @param members an array containing the memberdeclarations of this type
     *        <p>
     *        The {@link JMLInfoExtractor#parseClass} call operates on {@code this} while the
     *        receiver is still under initialization (EISOP initialization check); safe here
     *        because the JML modifiers only depend on the fields assigned in the previous lines
     *        of this constructor, suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:argument.type.incompatible")
    public TypeDeclaration(Modifier[] mods, ProgramElementName name, ProgramElementName fullName,
            MemberDeclaration[] members, boolean parentIsInterfaceDeclaration, boolean isLibrary) {
        super(mods);
        this.name = name;
        this.fullName = fullName;
        this.members = ImmutableList.asArray(members);
        this.parentIsInterfaceDeclaration = parentIsInterfaceDeclaration;
        this.isLibrary = isLibrary;
        this.jmlModifiers = JMLInfoExtractor.parseClass(this);
    }

    /**
     * @param children an ExtList of children.
     * @param name the ProgramElementName of the type May contain: several MemberDeclaration (as
     *        members of the type), a parentIsInterfaceDeclaration (indicating if parent is
     *        interface), several Modifier (as modifiers of the type decl), Comments
     *        <p>
     *        The {@link JMLInfoExtractor#parseClass} call operates on {@code this} while the
     *        receiver is still under initialization (EISOP initialization check); safe here
     *        because the JML modifiers only depend on the children set up in the previous lines
     *        of this constructor, suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:argument.type.incompatible")
    public TypeDeclaration(ExtList children, ProgramElementName name, ProgramElementName fullName,
            boolean isLibrary) {
        super(children);
        this.name = name;
        this.fullName = fullName;
        this.members =
            ImmutableList
                    .asArray(children.collect(MemberDeclaration.class));
        ParentIsInterfaceDeclaration piid = children.get(ParentIsInterfaceDeclaration.class);
        if (piid != null) {
            this.parentIsInterfaceDeclaration = (piid).getValue();
        } else {
            this.parentIsInterfaceDeclaration = false;
        }
        this.isLibrary = isLibrary;
        this.jmlModifiers = JMLInfoExtractor.parseClass(this);
    }

    /**
     * @param children an ExtList of children. May contain: a ProgramElementName (as name), several
     *        MemberDeclaration (as members of the type), a parentIsInterfaceDeclaration (indicating
     *        if parent is interface), several Modifier (as modifiers of the type decl), Comments
     */
    // ExtList.get(ProgramElementName.class) may be empty for anonymous classes and for
    // declarations created directly by njml (see JP2KeYConverter), where the name is deliberately
    // left unset; the resulting declaration is only used through null-guarded accessors, so the
    // @NonNull parameter contract is intentionally not met at the delegation site.
    @SuppressWarnings({ "NullAway", "nullness:argument.type.incompatible" })
    public TypeDeclaration(ExtList children, ProgramElementName fullName, boolean isLibrary) {
        this(children, children.get(ProgramElementName.class), fullName, isLibrary);
    }

    public SourceElement getFirstElement() {
        if (modArray != null && (!modArray.isEmpty())) {
            return modArray.get(0);
        } else {
            return this;
        }
    }

    public SourceElement getLastElement() {
        // end of member block
        return this;
    }

    /**
     * Get name.
     *
     * @return the string.
     */
    // name/fullName may legitimately be null for anonymous classes and for the
    // deprecated no-arg constructor's stub declarations (see the constructor above);
    // returning null here collides with the @NonNull contract of
    // NamedModelElement.getName(), which cannot be widened without ripple.
    @SuppressWarnings({ "NullAway", "nullness:return.type.incompatible" })
    public final String getName() {
        return (name == null) ? ((fullName == null) ? null : fullName.toString())
                : name.toString();
    }

    public String getFullName() {
        return (fullName == null) ? getName() : fullName.toString();
    }

    /**
     * returns the default value of the given type according to JLS 4.5.5
     *
     * @return the default value of the given type according to JLS 4.5.5
     */
    public NullLiteral getDefaultValue() {
        return NullLiteral.NULL;
    }

    /**
     * Get ProgramElementName.
     *
     * @return the ProgramElementName.
     */
    @SuppressWarnings("NullAway") // legacy AST node may be uninitialised; null means absent
    public ProgramElementName getProgramElementName() {
        return name;
    }


    /**
     * Get members.
     *
     * @return the member declaration array.
     */
    public ImmutableList<MemberDeclaration> getMembers() {
        return members;
    }

    public boolean isLibraryClass() {
        return isLibrary;
    }

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable Package getPackage(Services s) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }

    /**
     * returns the local declared supertypes
     */
    public abstract ImmutableList<KeYJavaType> getSupertypes();

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<ClassType> getAllSupertypes(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<Field> getFields(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }

    /**
     * [dlohner] The given parameter is obsolete with this implementation.
     */
    public ImmutableList<Field> getAllFields(Services services) {
        if (members == null) {
            return ImmutableList.nil();
        }

        ImmutableList<Field> result = ImmutableList.nil();

        for (MemberDeclaration member : members) {
            if (member instanceof FieldDeclaration) {
                for (FieldSpecification field : ((FieldDeclaration) member)
                        .getFieldSpecifications()) {
                    result = result.append(field);
                }
            }
        }

        return result;
    }

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<Method> getMethods(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }


    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<Method> getAllMethods(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<Constructor> getConstructors(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<ClassType> getTypes(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }

    /**
     * TO BE IMPLEMENTED
     */
    public @Nullable ImmutableList<ClassType> getAllTypes(Services services) {
        LOGGER.error("Method in class TypeDeclaration not implemented.");
        return null;
    }


    /**
     * Get the number of type declarations in this container.
     *
     * @return the number of type declarations.
     */
    public int getTypeDeclarationCount() {
        int count = 0;
        if (members != null) {
            for (int i = members.size() - 1; i >= 0; i -= 1) {
                if (members.get(i) instanceof TypeDeclaration) {
                    count += 1;
                }
            }
        }
        return count;
    }

    @Override
    public @NonNull ImmutableList<Modifier> getModifiers() {
        return modArray;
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
        if (members != null) {
            int s = members.size();
            for (int i = 0; i < s && index >= 0; i += 1) {
                MemberDeclaration md = members.get(i);
                if (md instanceof TypeDeclaration) {
                    if (index == 0) {
                        return (TypeDeclaration) md;
                    }
                    index -= 1;
                }
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Test whether the declaration is final.
     */
    public boolean isFinal() {
        return super.isFinal();
    }

    /**
     * Test whether the declaration is private.
     */
    public boolean isPrivate() {
        return super.isPrivate();
    }

    /**
     * Test whether the declaration is protected.
     */
    public boolean isProtected() {
        return super.isProtected();
    }

    /**
     * Test whether the declaration is public.
     */
    public boolean isPublic() {
        return parentIsInterfaceDeclaration || super.isPublic();
    }

    /**
     * Test whether the declaration is static.
     */
    public boolean isStatic() {
        return parentIsInterfaceDeclaration || super.isStatic();
    }

    /**
     * Test whether the declaration is strictfp.
     */
    public boolean isStrictFp() {
        return super.isStrictFp();
    }

    /**
     * Test whether the declaration is abstract.
     */
    public boolean isAbstract() {
        return super.isAbstract();
    }

    public boolean equals(@Nullable Object o) {
        if (o instanceof TypeDeclaration) {
            return java.util.Objects.requireNonNull(((TypeDeclaration) o).fullName)
                    .equals(fullName);
        } else
            return false;
    }

    public JMLModifiers getJmlModifiers() {
        return jmlModifiers;
    }
}
