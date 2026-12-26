/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;

import de.uka.ilkd.key.java.EnclosingClasses;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;

import org.key_project.logic.sort.Sort;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Expression resolvers are used by specification parsers (e.g. for JML or OCL) to translate complex
 * expressions to terms. Subclasses of this abstract base class deal with specific operators that
 * may occur in specification expressions.
 */
@NullMarked
public abstract class SLExpressionResolver {

    protected final JavaInfo javaInfo;
    protected final Services services;
    protected final SLResolverManager manager;
    protected final @Nullable KeYJavaType specInClass;

    protected SLExpressionResolver(JavaInfo javaInfo, SLResolverManager manager,
            @Nullable KeYJavaType specInClass) {
        assert javaInfo != null;
        assert manager != null;

        this.javaInfo = javaInfo;
        this.services = javaInfo.getServices();
        this.manager = manager;
        this.specInClass = specInClass;
    }


    /**
     * Returns the access of a member in specifications. It is the visibility that the
     * specification language gives the member, or else its Java access.
     *
     * @param md a member
     * @return {@code PUBLIC}, {@code PROTECTED} or {@code PRIVATE}, or null for package access
     */
    protected final @Nullable ModifierKind visibility(MemberDeclaration md) {
        final var specVisibility = manager.getSpecVisibility(md);
        if (specVisibility != null) {
            return specVisibility.getKind();
        }
        return md.isPublic() ? ModifierKind.PUBLIC
                : md.isProtected() ? ModifierKind.PROTECTED
                        : md.isPrivate() ? ModifierKind.PRIVATE : null;
    }

    /**
     * Returns whether a member is accessible in the class of the specification (JLS 6.6.1). A
     * private member is accessible in the whole top-level class that contains its declaration. A
     * member with package access is accessible in its package. A protected member is accessible
     * in its package and by the rule of {@link #isAccessibleInSubclass}.
     *
     * @param md the member
     * @param containingType the class that declares the member
     * @param receiverType the class of the receiver on which the member is accessed
     * @return true if the member is accessible
     */
    protected final boolean isVisible(MemberDeclaration md, KeYJavaType containingType,
            KeYJavaType receiverType) {
        final ModifierKind access = visibility(md);
        if (access == ModifierKind.PUBLIC) {
            return true;
        } else if (access == ModifierKind.PRIVATE) {
            final KeYJavaType specClass = requireSpecInClass();
            final EnclosingClasses enclosing = javaInfo.enclosingClasses();
            return enclosing.outermostClass(specClass)
                    .equals(enclosing.outermostClass(containingType));
        }
        return javaInfo.samePackage(requireSpecInClass(), containingType)
                || access == ModifierKind.PROTECTED
                        && isAccessibleInSubclass(md, containingType, receiverType);
    }

    /**
     * Returns whether a protected member is accessible outside its package (JLS 6.6.2.1). The
     * access must occur in the body of a subclass of the class that declares the member, which
     * includes the classes nested in the subclass. An instance member is accessible there only
     * on a receiver whose class is this subclass or a subclass of it.
     *
     * @param md the protected member
     * @param containingType the class that declares the member
     * @param receiverType the class of the receiver on which the member is accessed
     * @return true if the member is accessible
     */
    private boolean isAccessibleInSubclass(MemberDeclaration md, KeYJavaType containingType,
            KeYJavaType receiverType) {
        final KeYJavaType specClass = requireSpecInClass();
        final Sort containingSort =
            java.util.Objects.requireNonNull(containingType.getSort(), "containing type sort");
        final Sort receiverSort =
            java.util.Objects.requireNonNull(receiverType.getSort(), "receiver type sort");
        return javaInfo.enclosingClasses().innermost(specClass,
            subclass -> {
                final Sort subclassSort =
                    java.util.Objects.requireNonNull(subclass.getSort(), "subclass sort");
                return subclassSort.extendsTrans(containingSort)
                        && (md.isStatic() || receiverSort.extendsTrans(subclassSort)) ? subclass
                                : null;
            }) != null;
    }

    /** Returns the specification class or fails when member visibility needs it. */
    private KeYJavaType requireSpecInClass() {
        return java.util.Objects.requireNonNull(specInClass, "no spec-in class set");
    }


    /**
     * Resolves property calls on explicit receivers.
     *
     * @param receiver receiver (may *not* be null)
     * @param name name of the property
     * @param parameters the actual parameters, or null if not applicable
     * @return a suitable term or collection if successful, null otherwise
     * @throws SLTranslationException
     */
    protected abstract @Nullable SLExpression doResolving(@Nullable SLExpression receiver,
            String name,
            @Nullable SLParameters parameters) throws SLTranslationException;


    public final @Nullable SLExpression resolve(@Nullable SLExpression receiver, String name,
            @Nullable SLParameters parameters) throws SLTranslationException {
        if (!canHandleReceiver(receiver)) {
            return null;
        }
        return doResolving(receiver, name, parameters);
    }


    protected abstract boolean canHandleReceiver(@Nullable SLExpression receiver);
}
