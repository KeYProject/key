/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import java.util.Iterator;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.ParameterDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.op.IProgramMethod;

import org.key_project.util.java.CollectionUtil;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Provides utility methods which makes it easier to analyze the type hierarchy of
 * {@link KeYJavaType} instances with help of given {@link Services}.
 *
 * @author Martin Hentschel
 */
@NullMarked
public final class KeYTypeUtil {
    /**
     * Separator between packages and types.
     */
    public static final String PACKAGE_SEPARATOR = ".";

    /**
     * Forbid instances.
     */
    private KeYTypeUtil() {
    }

    /**
     * Checks if the given type is an inner or anonymous type.
     *
     * @param services The {@link Services} to use.
     * @param type The type to check.
     * @return {@code true} is inner or anonymous, {@code false} is not
     */
    public static boolean isInnerType(Services services, KeYJavaType type) {
        String parentName = getParentName(services, type);
        if (parentName != null) {
            return !services.getJavaInfo().isPackage(parentName);
        } else {
            return false; // Normal class in default package
        }
    }

    /**
     * Returns the name of the parent package/type or {@code null} if it has no one.
     *
     * @param services The {@link Services} to use.
     * @param type The type.
     * @return The parent package/type or {@code null} if it has no one.
     */
    public static @Nullable String getParentName(Services services, @Nullable KeYJavaType type) {
        return type != null ? getParentName(services, type.getFullName()) : null;
    }

    /**
     * Returns the name of the parent package/type or {@code null} if it has no one.
     *
     * @param services The {@link Services} to use.
     * @param fullName The name of the current package/type.
     * @return The parent package/type or {@code null} if it has no one.
     */
    private static @Nullable String getParentName(Services services, String fullName) {
        int lastSeparator = fullName.lastIndexOf(PACKAGE_SEPARATOR);
        if (lastSeparator >= 0) {
            String parentName = fullName.substring(0, lastSeparator);
            // Check if parentName is existing package or type (required for anonymous classes that
            // have multiple numbers like ClassContainer.DefaultChildClass.23543334.10115480)
            if (services.getJavaInfo().isPackage(parentName)) {
                return parentName;
            } else if (isType(services, parentName)) {
                return parentName;
            } else {
                return getParentName(services, parentName);
            }
        } else {
            return null;
        }
    }

    /**
     * Checks if the given full name is a type in KeY.
     *
     * @param services The services to use.
     * @param fullName The full name to check.
     * @return {@code true} = is type, {@code false} = is no type
     */
    public static boolean isType(Services services, String fullName) {
        return getType(services, fullName) != null;
    }

    /**
     * Returns the {@link KeYJavaType} fore the given name.
     *
     * @param services The {@link Services} to use.
     * @param fullName The full name of the requested {@link KeYJavaType}.
     * @return The found {@link KeYJavaType} or {@code null} if no type exist with the given name.
     */
    public static @Nullable KeYJavaType getType(Services services, String fullName) {
        try {
            return services.getJavaInfo().getKeYJavaType(fullName);
        } catch (Exception e) {
            return null; // RuntimeException is thrown if type not exist.
        }
    }

    /**
     * Checks if the given {@link KeYJavaType} is a library class.
     *
     * @param kjt The {@link KeYJavaType} to check.
     * @return {@code true} is library class, {@code false} is no library class.
     */
    public static boolean isLibraryClass(@Nullable KeYJavaType kjt) {
        final TypeDeclaration typeDeclaration =
            kjt != null && kjt.getJavaType() instanceof TypeDeclaration td ? td : null;
        return typeDeclaration != null && typeDeclaration.isLibraryClass();
    }

    /**
     * Checks if the given {@link IProgramMethod} is an implicit constructor.
     *
     * @param pm The {@link IProgramMethod} to check.
     * @return {@code true} is implicit constructor, {@code false} is no implicit constructor (e.g.
     *         method or explicit construcotr).
     */
    public static boolean isImplicitConstructor(@Nullable IProgramMethod pm) {
        return pm != null && PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER
                .equals(pm.getName());
    }

    /**
     * Returns the {@link IProgramMethod} of the explicit constructor for the given implicit
     * constructor.
     *
     * @param services The {@link Services} to use.
     * @param implicitConstructor The implicit constructor.
     * @return The found explicit constructor or {@code null} if not available.
     */
    public static @Nullable IProgramMethod findExplicitConstructor(@Nullable Services services,
            @Nullable final IProgramMethod implicitConstructor) {
        if (services != null && implicitConstructor != null) {
            Iterable<IProgramMethod> pms = services.getJavaInfo().getConstructors(
                Objects.requireNonNull(implicitConstructor.getContainerType(),
                    "container type of " + implicitConstructor));
            return CollectionUtil.search(pms, element -> {
                if (implicitConstructor.getParameterDeclarationCount() == element
                        .getParameterDeclarationCount()) {
                    Iterator<ParameterDeclaration> implicitIter = Objects.requireNonNull(
                        implicitConstructor.getParameters(), "parameters of " + implicitConstructor)
                            .iterator();
                    Iterator<ParameterDeclaration> elementIter = Objects.requireNonNull(
                        element.getParameters(), "parameters of " + element).iterator();
                    boolean sameTypes = true;
                    while (sameTypes && implicitIter.hasNext() && elementIter.hasNext()) {
                        ParameterDeclaration implicitNext = implicitIter.next();
                        ParameterDeclaration elementNext = elementIter.next();
                        sameTypes = Objects.requireNonNull(implicitNext.getTypeReference(),
                            "type reference of " + implicitNext)
                                .equals(Objects.requireNonNull(elementNext.getTypeReference(),
                                    "type reference of " + elementNext));
                    }
                    return sameTypes;
                } else {
                    return false;
                }
            });
        } else {
            return null;
        }
    }

    /**
     * Resolves the type of the given {@link ParameterDeclaration}.
     *
     * @param parameterDeclaration The {@link ParameterDeclaration} to resolve.
     * @return The full qualified type name or {@code null} if the given
     *         {@link ParameterDeclaration} is {@code null}.
     */
    public static @Nullable String resolveType(
            @Nullable ParameterDeclaration parameterDeclaration) {
        return parameterDeclaration != null ? resolveType(parameterDeclaration.getTypeReference())
                : null;
    }

    /**
     * Resolves the type of the given {@link TypeReference}.
     *
     * @param typeReference The {@link TypeReference} to resolve.
     * @return The full qualified type name or {@code null} if the given {@link TypeReference} is
     *         {@code null}.
     */
    public static @Nullable String resolveType(@Nullable TypeReference typeReference) {
        return typeReference != null ? resolveType(typeReference.getKeYJavaType()) : null;
    }

    /**
     * Resolves the type of the given {@link Type}.
     *
     * @param type The {@link Type} to resolve.
     * @return The full qualified type name or {@code null} if the given {@link Type} is
     *         {@code null}.
     */
    public static @Nullable String resolveType(@Nullable Type type) {
        if (type instanceof KeYJavaType) {
            return resolveType(((KeYJavaType) type).getJavaType());
        } else if (type instanceof ArrayType arrayType) {
            StringBuilder sb = new StringBuilder();
            sb.append(resolveType(arrayType.getBaseType()));
            for (int i = 0; i < arrayType.getDimension(); i++) {
                sb.append("[]");
            }
            return sb.toString();
        } else {
            return type != null ? type.getFullName() : null;
        }
    }
}
