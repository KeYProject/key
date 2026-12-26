/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.FieldDeclaration;
import de.uka.ilkd.key.java.ast.declaration.FieldSpecification;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.ldt.FinalHeapResolution;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.speclang.HeapContext;

import org.key_project.logic.TermCreationException;
import org.key_project.logic.op.Function;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Resolver for attributes (i.e., fields).
 */
@NullMarked
public final class SLAttributeResolver extends SLExpressionResolver {

    public SLAttributeResolver(JavaInfo javaInfo, SLResolverManager manager,
            @Nullable KeYJavaType specInClass) {
        super(javaInfo, manager, specInClass);
    }


    /**
     * A field together with its declaration.
     *
     * @param field the field
     * @param declaration the declaration of the field
     * @param declaring the class that declares the field
     */
    private record Member(ProgramVariable field, FieldDeclaration declaration,
            KeYJavaType declaring) {
    }

    /**
     * Returns the fields with the given name that are members of a class (JLS 8.2, 8.3). A field
     * declared in the class is the only one, because it hides the fields of the supertypes with
     * this name. Otherwise the members are the fields that the class inherits from its direct
     * supertypes. Two different fields in the result make the name ambiguous.
     *
     * @param name the name of the field
     * @param type the class
     * @return the fields, each with its declaration
     */
    private List<Member> memberFields(String name, KeYJavaType type) {
        assert type.getJavaType() instanceof TypeDeclaration
                : "type %s is primitive, lookup for %s".formatted(type, name);
        final TypeDeclaration td = (TypeDeclaration) type.getJavaType();
        for (MemberDeclaration md : java.util.Objects.requireNonNull(td).getMembers()) {
            if (md instanceof FieldDeclaration declaration) {
                for (FieldSpecification fs : declaration.getFieldSpecifications()) {
                    if (fs.getProgramName().equals(name)) {
                        return List.of(
                            new Member((ProgramVariable) fs.getProgramVariable(), declaration,
                                type));
                    }
                }
            }
        }

        ImmutableList<KeYJavaType> sups = td.getSupertypes();
        if (sups.isEmpty() && !type.equals(javaInfo.getJavaLangObject())) {
            sups = sups.prepend(javaInfo.getJavaLangObject());
        }
        final List<Member> inherited = new ArrayList<>();
        for (KeYJavaType sup : sups) {
            for (Member member : memberFields(name, sup)) {
                if (inherits(type, sup, member) && inherited.stream()
                        .noneMatch(other -> other.field() == member.field())) {
                    inherited.add(member);
                }
            }
        }
        return inherited;
    }

    /**
     * Returns whether a class inherits a field from one of its direct supertypes (JLS 8.2). A
     * private field is not inherited. A field with package access is inherited only by a class
     * in the package of the supertype. The access is the one that holds in specifications
     * ({@link #visibility}).
     *
     * @param type the class
     * @param supertype a direct supertype of {@code type} that has the field as a member
     * @param member the field
     * @return true if {@code type} inherits the field
     */
    private boolean inherits(KeYJavaType type, KeYJavaType supertype, Member member) {
        final ModifierKind access = visibility(member.declaration());
        return access == ModifierKind.PUBLIC || access == ModifierKind.PROTECTED
                || access != ModifierKind.PRIVATE && (javaInfo.isInterface(member.declaring())
                        || javaInfo.samePackage(type, supertype));
    }

    /**
     * Returns the field that a name denotes on a receiver of the given class (JLS 15.11.1). It
     * is the field with this name that is a member of the class ({@link #memberFields}) and
     * accessible in the class of the specification.
     *
     * @param name the name of the field
     * @param type the class of the receiver
     * @return the field, or null if the class has no accessible member with this name
     * @throws SLTranslationException if the class has two accessible members with this name
     */
    private @Nullable ProgramVariable memberField(String name, KeYJavaType type)
            throws SLTranslationException {
        final List<Member> accessible = memberFields(name, type).stream()
                .filter(member -> isVisible(member.declaration(), member.declaring(), type))
                .toList();
        if (accessible.size() > 1) {
            throw manager.excManager.createException("Reference to field " + name
                + " is ambiguous: " + type.getFullName() + " inherits it from "
                + accessible.get(0).declaring().getFullName() + " and "
                + accessible.get(1).declaring().getFullName());
        }
        return accessible.isEmpty() ? null : accessible.get(0).field();
    }


    @Override
    protected boolean canHandleReceiver(@Nullable SLExpression receiver) {
        return receiver != null;
    }


    @Override
    protected @Nullable SLExpression doResolving(@Nullable SLExpression receiver, String name,
            @Nullable SLParameters parameters) throws SLTranslationException {
        if (parameters != null) {
            return null;
        }

        final SLExpression recv = Objects.requireNonNull(receiver, "no receiver");
        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();
        final JTerm recTerm = recv.getTerm();

        // $inv and <inv_free> are special cases
        // (because they're predicates, not boolean attributes)
        if (name.equals(PipelineConstants.IMPLICIT_OBJECT_INVARIANT) && recv.isTerm()) {
            return new SLExpression(services.getTermBuilder()
                    .inv(Objects.requireNonNull(recTerm, "no receiver term")));
        }
        if (name.equals(PipelineConstants.IMPLICIT_OBJECT_FREE_INVARIANT) && recv.isTerm()) {
            return new SLExpression(services.getTermBuilder()
                    .invFree(Objects.requireNonNull(recTerm, "no receiver term")));
        }


        ProgramVariable attribute;
        try {
            // try as fully qualified name
            attribute = javaInfo.getAttribute(name);
        } catch (IllegalArgumentException e) {
            // a member of the class of the receiver
            final KeYJavaType type = receiver.getType();
            attribute = memberField(name, java.util.Objects.requireNonNull(type));
            if (attribute == null) {
                attribute = memberField(PipelineConstants.FINAL_VAR_PREFIX + name,
                    java.util.Objects.requireNonNull(type));
            }
        }

        if (attribute != null) {
            if (recTerm == null && !attribute.isStatic()) {
                throw manager.excManager.createException(
                    "Reference to non-static field without receiver: " + attribute.name());
            } else if (attribute instanceof ProgramConstant) {
                return new SLExpression(services.getTermBuilder().var(attribute),
                    Objects.requireNonNull(attribute.getKeYJavaType(), "no attribute type"));
            } else if (attribute == javaInfo.getArrayLength()) {
                return new SLExpression(
                    services.getTermBuilder().dotLength(Objects.requireNonNull(recTerm,
                        "no receiver term")),
                    Objects.requireNonNull(attribute.getKeYJavaType(), "no attribute type"));
            } else {
                try {
                    final Function fieldSymbol =
                        java.util.Objects.requireNonNull(heapLDT)
                                .getFieldSymbolForPV((LocationVariable) attribute, services);
                    JTerm attributeTerm;
                    if (attribute.isModel()) {
                        List<LocationVariable> heaps =
                            HeapContext.getModifiableHeaps(services, false);
                        JTerm[] subs = new JTerm[fieldSymbol.arity()];
                        for (int j = 0; j < heaps.size(); j++) {
                            subs[j] = services.getTermBuilder().var(heaps.get(j));
                        }
                        if (!attribute.isStatic()) {
                            subs[heaps.size()] =
                                Objects.requireNonNull(recTerm, "no receiver term");
                        }
                        attributeTerm = services.getTermBuilder().func(fieldSymbol, subs);
                    } else if (attribute.isStatic()) {
                        if (attribute.isFinal() && FinalHeapResolution.recallIsFinalEnabled()) {
                            attributeTerm = services.getTermBuilder()
                                    .staticFinalDot(attribute.sort(), fieldSymbol);
                        } else {
                            attributeTerm =
                                services.getTermBuilder().staticDot(attribute.sort(), fieldSymbol);
                        }
                    } else if (attribute.isFinal() && FinalHeapResolution.recallIsFinalEnabled()) {
                        attributeTerm = services.getTermBuilder().finalDot(attribute.sort(),
                            Objects.requireNonNull(recTerm, "no receiver term"), fieldSymbol);
                    } else {
                        attributeTerm = services.getTermBuilder().dot(attribute.sort(),
                            Objects.requireNonNull(recTerm, "no receiver term"), fieldSymbol);
                    }
                    return new SLExpression(attributeTerm,
                        Objects.requireNonNull(attribute.getKeYJavaType(), "no attribute type"));
                } catch (TermCreationException e) {
                    throw manager.excManager.createException(
                        "Wrong attribute reference \"" + name + "\": " + e.getMessage());
                }
            }
        }

        return null;
    }
}
