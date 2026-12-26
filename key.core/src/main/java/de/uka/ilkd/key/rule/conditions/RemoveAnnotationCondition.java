/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import java.util.Arrays;
import java.util.Objects;

import de.uka.ilkd.key.java.ast.annotation.Annotation;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.LogicServices;
import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.VariableCondition;
import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * This variable condition can be used to create a copy of a {@link SchemaVariable}
 * that has all instances of a specific {@link Annotation} removed from its
 * {@link TypeReference}.
 *
 * @author Daniel Grévent
 */
@NullMarked
public final class RemoveAnnotationCondition implements VariableCondition {
    private static final Sort[] ALLOWED = { ProgramSVSort.SIMPLE_NEW };

    private final SchemaVariable read, store;
    private final String annot;

    /**
     * create an instance of the variable condition.
     *
     * @param store the {@link SchemaVariable} in which the new copy is stored.
     * @param read the {@link SchemaVariable} that gets copied.
     * @param annot the fully qualified name of the {@link Annotation} to remove.
     *
     * @throws IllegalArgumentException if <code>read</code> or <code>store</code>
     *         are not a `SimpleInstanceCreation`.
     */
    public RemoveAnnotationCondition(SchemaVariable store, SchemaVariable read, String annot) {
        if (!store.sort().equals(read.sort())) {
            throw new IllegalArgumentException("Expected left and right to have the same sort!");
        }

        if (!Arrays.stream(ALLOWED).anyMatch(read.sort()::equals)) {
            throw new IllegalArgumentException(
                "Unsupported sort: " + read.sort() + ", supported: " +
                    Arrays.stream(ALLOWED).map(s -> s.toString()).reduce("",
                        (a, b) -> a + " " + b));
        }

        this.read = read;
        this.store = store;
        this.annot = annot;
    }

    @Override
    public MatchResultInfo check(@Nullable SchemaVariable var,
            @Nullable SyntaxElement instCandidate,
            @NonNull MatchResultInfo matchCond, @NonNull LogicServices logicServices) {

        final var svInst = (SVInstantiations) matchCond.getInstantiations();

        if (svInst.getInstantiation(store) != null ||
                svInst.getInstantiation(read) == null) {
            return matchCond;
        }

        if (svInst.getInstantiation(read) instanceof New n) {
            TypeReference tRef = removeAnnotation(n.getTypeReference());
            New replacement = newFromTypeRef(n, tRef);

            return matchCond.setInstantiations(
                svInst.add(store, replacement, logicServices));
        }

        return matchCond;
    }

    private TypeReference removeAnnotation(TypeReference tRef) {
        Annotation[] filtered = tRef.getAnnotations()
                .stream()
                .filter(a -> !a.getKeyJavaType().getFullName().equals(annot))
                .toArray(Annotation[]::new);

        return new TypeRef(
            tRef.getProgramElementName(),
            ImmutableList.of(filtered), tRef.getDimensions(),
            tRef.getReferencePrefix(),
            Objects.requireNonNull(tRef.getKeYJavaType(), "no KeYJavaType for " + tRef));
    }

    private static New newFromTypeRef(New n, TypeReference tRef) {
        return new New(
            n.getPositionInfo(),
            Arrays.asList(n.getComments()),
            n.getArguments(),
            tRef,
            n.getClassDeclaration(),
            n.getReferencePrefix());
    }

    @Override
    public String toString() {
        return "\\removeAnnotation(" + store + ", " + read + ", " + annot + ")";
    }
}
