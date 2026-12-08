/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.translation;

import java.util.List;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.FieldDeclaration;
import de.uka.ilkd.key.java.ast.declaration.FieldSpecification;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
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

import org.jspecify.annotations.Nullable;

/**
 * Resolver for attributes (i.e., fields).
 */
public final class SLAttributeResolver extends SLExpressionResolver {

    public SLAttributeResolver(JavaInfo javaInfo, SLResolverManager manager,
            KeYJavaType specInClass) {
        super(javaInfo, manager, specInClass);
    }


    /**
     * Returns the field with the given name that is a member of the class of the receiver
     * (JLS 8.2) and accessible in the class of the specification. A field declared in the class
     * hides a field of a supertype with the same name.
     *
     * @param name the name of the field
     * @param type the class of the receiver or one of its supertypes, searched for the field
     * @param receiverType the class of the receiver
     * @return the field, or null if the class of the receiver has no such member
     */
    private @Nullable ProgramVariable memberField(String name, KeYJavaType type,
            KeYJavaType receiverType) {
        assert type.getJavaType() instanceof TypeDeclaration
                : "type %s is primitive, lookup for %s".formatted(type, name);
        final TypeDeclaration td = (TypeDeclaration) type.getJavaType();
        for (MemberDeclaration md : td.getMembers()) {
            if (md instanceof FieldDeclaration && isVisible(md, type)
                    && javaInfo.isMember(receiverType, type, visibility(md))) {
                for (FieldSpecification fs : ((FieldDeclaration) md).getFieldSpecifications()) {
                    if (fs.getProgramName().equals(name)) {
                        return (ProgramVariable) fs.getProgramVariable();
                    }
                }
            }
        }

        ImmutableList<KeYJavaType> sups = td.getSupertypes();
        if (sups.isEmpty() && !type.equals(javaInfo.getJavaLangObject())) {
            sups = sups.prepend(javaInfo.getJavaLangObject());
        }
        for (KeYJavaType sup : sups) {
            final ProgramVariable res = memberField(name, sup, receiverType);
            if (res != null) {
                return res;
            }
        }
        return null;
    }


    @Override
    protected boolean canHandleReceiver(SLExpression receiver) {
        return receiver != null;
    }


    @Override
    protected SLExpression doResolving(SLExpression receiver, String name, SLParameters parameters)
            throws SLTranslationException {
        if (parameters != null) {
            return null;
        }

        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();
        final JTerm recTerm = receiver.getTerm();

        // $inv and <inv_free> are special cases
        // (because they're predicates, not boolean attributes)
        if (name.equals(PipelineConstants.IMPLICIT_OBJECT_INVARIANT) && receiver.isTerm()) {
            return new SLExpression(services.getTermBuilder().inv(receiver.getTerm()));
        }
        if (name.equals(PipelineConstants.IMPLICIT_OBJECT_FREE_INVARIANT) && receiver.isTerm()) {
            return new SLExpression(services.getTermBuilder().invFree(receiver.getTerm()));
        }


        ProgramVariable attribute;
        try {
            // try as fully qualified name
            attribute = javaInfo.getAttribute(name);
        } catch (IllegalArgumentException e) {
            // a member of the class of the receiver
            final KeYJavaType type = receiver.getType();
            attribute = memberField(name, type, type);
            if (attribute == null) {
                attribute = memberField(PipelineConstants.FINAL_VAR_PREFIX + name, type, type);
            }
        }

        if (attribute != null) {
            if (recTerm == null && !attribute.isStatic()) {
                throw manager.excManager.createException(
                    "Reference to non-static field without receiver: " + attribute.name());
            } else if (attribute instanceof ProgramConstant) {
                return new SLExpression(services.getTermBuilder().var(attribute),
                    attribute.getKeYJavaType());
            } else if (attribute == javaInfo.getArrayLength()) {
                return new SLExpression(services.getTermBuilder().dotLength(recTerm),
                    attribute.getKeYJavaType());
            } else {
                try {
                    final Function fieldSymbol =
                        heapLDT.getFieldSymbolForPV((LocationVariable) attribute, services);
                    JTerm attributeTerm;
                    if (attribute.isModel()) {
                        List<LocationVariable> heaps =
                            HeapContext.getModifiableHeaps(services, false);
                        JTerm[] subs = new JTerm[fieldSymbol.arity()];
                        for (int j = 0; j < heaps.size(); j++) {
                            subs[j] = services.getTermBuilder().var(heaps.get(j));
                        }
                        if (!attribute.isStatic()) {
                            subs[heaps.size()] = recTerm;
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
                            recTerm, fieldSymbol);
                    } else {
                        attributeTerm =
                            services.getTermBuilder().dot(attribute.sort(), recTerm, fieldSymbol);
                    }
                    return new SLExpression(attributeTerm, attribute.getKeYJavaType());
                } catch (TermCreationException e) {
                    throw manager.excManager.createException(
                        "Wrong attribute reference \"" + name + "\": " + e.getMessage());
                }
            }
        }

        return null;
    }
}
