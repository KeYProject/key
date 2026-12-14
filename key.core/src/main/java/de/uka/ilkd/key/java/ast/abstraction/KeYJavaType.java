/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.abstraction;

import java.util.Comparator;
import java.util.Objects;
import java.util.Optional;

import de.uka.ilkd.key.java.ast.expression.literal.Literal;
import de.uka.ilkd.key.java.ast.reference.PackageReference;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.ProgramElementName;

import org.key_project.logic.sort.Sort;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The KeY java type realises a tuple (sort, type) of a logic sort and the java type (for example a
 * class declaration). In contrast to other classes the KeYJavaType is <emph>not</emph> immutable,
 * so use it with care.
 */
@NullMarked
public class KeYJavaType implements Type {

    /** Special return "type" for void methods. */
    public static final KeYJavaType VOID_TYPE = new KeYJavaType(JavaDLTheory.ANY);

    /** the AST type */
    private @Nullable Type javaType = null;
    /** the logic sort */
    private @Nullable Sort sort = null;
    /**
     * Whether this is a synthetic, internal type (e.g. the {@code __Default__} default-execution-
     * context class) that should be hidden from user-facing type enumerations. Set once, at load,
     * before any concurrent read; see
     * {@link de.uka.ilkd.key.java.JavaInfo#getAllKeYJavaTypes(boolean)}.
     */
    private boolean internal = false;

    /** creates a new KeYJavaType */
    public KeYJavaType() {}

    /** creates a new KeYJavaType */
    public KeYJavaType(Type javaType, Sort sort) {
        this.javaType = Objects.requireNonNull(javaType);
        this.sort = Objects.requireNonNull(sort);
    }

    /**
     * Creates a new KeYJavaType from the given sort; the {@link #setSort} call operates on
     * {@code this} while the receiver is still under initialization (EISOP initialization
     * check), safe here because it only assigns the freshly-constructed {@code sort} instance
     * field, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    public KeYJavaType(Sort sort) {
        setSort(Objects.requireNonNull(sort));
    }

    /**
     * Creates a new KeYJavaType from the given type; the {@link #setJavaType} call operates on
     * {@code this} while the receiver is still under initialization (EISOP initialization
     * check), safe here because it only assigns the freshly-constructed {@code type} instance
     * field, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    public KeYJavaType(Type type) {
        setJavaType(Objects.requireNonNull(type));
    }

    public void setJavaType(@Nullable Type type) {
        javaType = type;
    }

    public void setSort(@Nullable Sort s) {
        sort = s;
    }

    public @Nullable Type getJavaType() {
        return javaType;
    }

    public @Nullable Sort getSort() {
        return sort;
    }

    /**
     * @return whether this is a synthetic, internal type that is hidden from user-facing type
     *         enumerations (see {@link #markInternal()})
     */
    public boolean isInternal() {
        return internal;
    }

    /**
     * Marks this type as synthetic/internal so it stays out of user-facing enumerations
     * ({@link de.uka.ilkd.key.java.JavaInfo#getAllKeYJavaTypes(boolean)}).
     */
    public void markInternal() {
        this.internal = true;
    }

    /**
     * Returns the default value of the given type according to JLS Sect. 4.5.5; returns null if
     * this is not a real Java type.
     *
     * @return the default value of the given type according to JLS Sect. 4.5.5
     */
    public @Nullable Literal getDefaultValue() {
        if (javaType == null) {
            return null;
        }
        return javaType.getDefaultValue();
    }

    public String toString() {
        if (this == VOID_TYPE) {
            return "KeYJavaType:void";
        }
        if (javaType == null) {
            return "KeYJavaType:null," + sort;
        }
        return "(type, sort): (" + javaType.getName() + "," + sort + ")";
    }

    public String getFullName() {
        Sort sort = getSort();
        return Optional.ofNullable(getJavaType()).map(Type::getFullName)
                .orElse(
                    sort != null ? sort.name().toString() : "This should never be seen");
    }

    public String getName() {
        if (javaType != null) {
            // any resolved java type carries a name (NamedModelElement.getName() is declared
            // @Nullable in general, but a non-null javaType always has one)
            return Objects.requireNonNull(javaType.getName(), "no name for type");
        } else {
            return Objects.requireNonNull(sort, "no sort for type").name().toString();
        }
    }

    @Override
    public boolean equals(@Nullable Object o) {
        if (o == this) {
            return true;
        }
        if (o == null || o.getClass() != this.getClass()) {
            return false;
        }
        try {
            return (Objects.equals(javaType, ((KeYJavaType) o).javaType))
                    && Objects.equals(sort, ((KeYJavaType) o).sort);
        } catch (Exception e) {
            return false;
        }
    }

    @Override
    public int hashCode() {
        return getFullName().hashCode();
    }


    /**
     * Returns the reference to the package of this type, or null for the default package. The
     * package is the full name without the name. The name of a member type contains the names of
     * its enclosing types.
     *
     * @return the package reference, or null
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public PackageReference createPackagePrefix() {
        final String fullName = getFullName();
        final String name = getName();
        final int end = fullName.endsWith("." + name) ? fullName.length() - name.length() : 0;
        PackageReference ref = null;
        String rest = fullName.substring(0, end);
        while (rest.indexOf('.') > 0) {
            String part = rest.substring(0, rest.indexOf('.'));
            rest = rest.substring(rest.indexOf('.') + 1);
            ref = new PackageReference(new ProgramElementName(part), ref);
        }
        return ref;
    }

    public static final class LexicographicalKeYJavaTypeOrder<T extends KeYJavaType>
            implements Comparator<T> {
        public int compare(T arg0, T arg1) {
            return arg0.getFullName().compareTo(arg1.getFullName());
        }
    }
}
