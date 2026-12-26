/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.reference.PackageReference;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The lexically enclosing classes of a class, with the lookups that Java defines on them.
 * <p>
 * A name without qualifier denotes a member of the innermost class that has a member of this
 * name. The candidates are the class that contains the name and the classes that lexically enclose
 * it (JLS 6.4.1). {@link #innermost} is this search. An instance member of an enclosing class is
 * accessed on a lexically enclosing instance of the current object (JLS 8.1.3).
 * {@link #instance} is this object.
 */
@NullMarked
public final class EnclosingClasses {

    private final JavaInfo javaInfo;

    EnclosingClasses(JavaInfo javaInfo) {
        this.javaInfo = javaInfo;
    }

    /**
     * A lookup in one class.
     *
     * @param <T> the kind of member that is looked up
     * @param <E> the exception of a failed lookup
     */
    @FunctionalInterface
    public interface Lookup<T, E extends Exception> {
        /**
         * Returns the member that the lookup finds in a class.
         *
         * @param type the class
         * @return the member, or null if the class has no such member
         * @throws E if the lookup fails
         */
        @Nullable
        T in(KeYJavaType type) throws E;
    }

    /**
     * A member together with the class in which a search found it.
     *
     * @param owner the class
     * @param member the member
     * @param <T> the kind of member
     */
    public record Found<T>(KeYJavaType owner, T member) {
    }

    /**
     * Returns the class that directly encloses a member class.
     *
     * @param type a class
     * @return the enclosing class, or null for a top-level class
     */
    public @Nullable KeYJavaType enclosingClass(KeYJavaType type) {
        final PackageReference prefix = type.createPackagePrefix();
        return prefix == null || javaInfo.isPackage(prefix.toString()) ? null
                : javaInfo.getTypeByClassName(prefix.toString());
    }

    /**
     * Returns the outermost class that lexically encloses a class.
     *
     * @param type a class
     * @return the top-level class that contains {@code type}, or {@code type} if it is one
     */
    public KeYJavaType outermostClass(KeYJavaType type) {
        KeYJavaType result = type;
        for (KeYJavaType e = enclosingClass(type); e != null; e = enclosingClass(e)) {
            result = e;
        }
        return result;
    }

    /**
     * Returns the innermost class in which a lookup finds a member. The search starts at
     * {@code type} and continues with the classes that lexically enclose it.
     *
     * @param type the class where the search starts
     * @param lookup the lookup in one class
     * @param <T> the kind of member
     * @param <E> the exception of a failed lookup
     * @return the member with its class, or null if no class on this path has such a member
     * @throws E if a lookup fails
     */
    public <T, E extends Exception> @Nullable Found<T> innermost(KeYJavaType type,
            Lookup<T, E> lookup) throws E {
        for (KeYJavaType current = type; current != null; current = enclosingClass(current)) {
            final T member = lookup.in(current);
            if (member != null) {
                return new Found<>(current, member);
            }
        }
        return null;
    }

    /**
     * Returns the innermost class that has {@code member} as a member. The search starts at
     * {@code type} and continues with the classes that lexically enclose it.
     *
     * @param type the class where the search starts
     * @param member a field, method or member class
     * @param declaring the class that declares {@code member}
     * @return the class, or null if no class on this path has the member
     */
    public @Nullable KeYJavaType innermostClassWithMember(KeYJavaType type,
            MemberDeclaration member, KeYJavaType declaring) {
        final Found<KeYJavaType> found =
            innermost(type, c -> javaInfo.isMember(c, member, declaring) ? c : null);
        return found == null ? null : found.owner();
    }

    /**
     * Returns the innermost class that has the inner class {@code C} as a member. An instance
     * creation {@code new C(...)} without qualifier takes its enclosing instance from this class
     * (JLS 15.9.2). The search starts at {@code context} and continues with the classes that
     * lexically enclose it.
     *
     * @param memberClass the inner class {@code C}
     * @param context the class that contains the reference to {@code C}
     * @return the class
     * @throws IllegalArgumentException if no class on this path has {@code C} as a member
     */
    public KeYJavaType ownerOfMemberClass(KeYJavaType memberClass, KeYJavaType context) {
        final KeYJavaType declaring = enclosingClass(memberClass);
        final KeYJavaType owner = declaring == null ? null
                : innermostClassWithMember(context,
                    java.util.Objects.requireNonNull((TypeDeclaration) memberClass.getJavaType()),
                    declaring);
        if (owner == null) {
            throw new IllegalArgumentException("No enclosing class of " + context.getFullName()
                + " has the member class " + memberClass.getFullName());
        }
        return owner;
    }

    /**
     * Returns the lexically enclosing instance of an object with respect to an enclosing class
     * (JLS 8.1.3). It is the object itself if {@code owner} is its class. Otherwise it is read
     * from the field {@code $enclosingThis} of each inner class between the two classes.
     *
     * @param self the object
     * @param type the class of {@code self}
     * @param owner {@code type} or a class that encloses it
     * @return the instance. It is null if {@code owner} does not enclose {@code type} or a class
     *         between them is no inner class.
     */
    public @Nullable JTerm instance(JTerm self, KeYJavaType type, KeYJavaType owner) {
        JTerm result = self;
        KeYJavaType current = type;
        while (!java.util.Objects.requireNonNull(current).equals(owner)) {
            final ProgramVariable field =
                javaInfo.getAttribute(PipelineConstants.IMPLICIT_ENCLOSING_THIS, current);
            if (field == null) {
                return null;
            }
            result = javaInfo.getServices().getTermBuilder().dot(field.sort(), result,
                (LocationVariable) field);
            current = field.getKeYJavaType();
        }
        return result;
    }
}
