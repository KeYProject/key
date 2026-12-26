/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.stream.Collectors;

import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.speclang.njml.JmlAst;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.*;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.*;

/**
 * A JML specification case (i.e., more or less an operation contract) in textual form. Is also used
 * for block contracts.
 */
public final class TextualJMLSpecCase extends TextualJMLConstruct {
    private final Behavior behavior;
    private ArrayList<Entry> clauses = new ArrayList<>(16);
    /**
     * The names under which the clauses refer to the parameters of the method, in parameter order.
     * The value {@code null} stands for the names in the method declaration.
     */
    private @Nullable ImmutableList<String> parameterNames;

    /**
     * Creates a copy of a specification case with its name, clauses and parameter names.
     *
     * @param specCase the specification case to copy
     */
    public TextualJMLSpecCase(TextualJMLSpecCase specCase) {
        this(specCase.modifiers, specCase.behavior);
        name = specCase.name;
        clauses.addAll(specCase.clauses);
        parameterNames = specCase.parameterNames;
    }

    public TextualJMLSpecCase(ImmutableList<JMLModifier> modifiers, @NonNull Behavior behavior) {
        super(modifiers);
        if (behavior == null) {
            throw new IllegalArgumentException();
        }
        this.behavior = behavior;
    }

    public ImmutableList<JmlAst> getRequiresFree(Name toString) {
        return getList(REQUIRES_FREE, toString);
    }

    public ImmutableList<JmlAst> getEnsuresFree(Name toString) {
        return getList(ENSURES_FREE, toString);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<JmlAst> getAssignableFree(Name toString) {
        return getList(ASSIGNABLE_FREE, toString);
    }

    private ImmutableList<JmlAst> getList(@NonNull ClauseHd clause,
            @NonNull Name heap) {
        List<JmlAst> seq =
            clauses.stream().filter(it -> it.clauseType.equals(clause))
                    .filter(it -> Objects.equals(it.heap, heap)).map(it -> it.ctx)
                    .collect(Collectors.toList());
        return ImmutableList.fromList(seq);
    }

    public ImmutableList<JmlAst> getAccessible(Name heap) {
        return getList(ACCESSIBLE, heap);
    }

    public ImmutableList<JmlAst> getAxioms(Name heap) {
        return getList(AXIOMS, heap);
    }

    public ImmutableList<JmlAst> getEnsures(Name heap) {
        return getList(ENSURES, heap);
    }

    public ImmutableList<JmlAst> getRequires(Name heap) {
        return getList(REQUIRES, heap);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<JmlAst> getAssignable(Name heap) {
        return getList(ASSIGNABLE, heap);
    }

    public ImmutableList<JmlAst> getDecreases() {
        return getList(DECREASES);
    }

    public Iterable<JmlAst> getClauses() {
        return clauses.stream().map(it -> it.ctx).collect(Collectors.toList());
    }

    /**
     * Heap-independent clauses
     */
    public enum Clause {
        MEASURED_BY, WORKING_SPACE, SIGNALS, DIVERGES, DEPENDS, BREAKS, CONTINUES, RETURNS,
        DECREASES, SIGNALS_ONLY, ABBREVIATION, INFORMATION_FLOW
    }

    /**
     * Heap-dependent clauses
     * Note that the name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public enum ClauseHd {
        ACCESSIBLE, ASSIGNABLE, ASSIGNABLE_FREE, REQUIRES, REQUIRES_FREE, ENSURES, ENSURES_FREE,
        AXIOMS,
    }


    static class Entry {
        final Object clauseType;
        final JmlAst ctx;
        final Name heap;

        Entry(Object clauseType, JmlAst ctx, Name heap) {
            this.clauseType = clauseType;
            this.ctx = ctx;
            this.heap = heap;
        }

        Entry(Object clauseType, JmlAst ctx) {
            this(clauseType, ctx, null);
        }
    }

    public TextualJMLSpecCase addClause(Clause clause, JmlAst ctx) {
        if (clauses.isEmpty()) {
            setPosition(ctx);
        }
        clauses.add(new Entry(clause, ctx));
        return this;
    }

    public TextualJMLSpecCase addClause(ClauseHd clause, JmlAst ctx) {
        return addClause(clause, null, ctx);
    }

    public TextualJMLSpecCase addClause(ClauseHd clause, @Nullable Name heapName,
            JmlAst ctx) {
        if (heapName == null) {
            heapName = HeapLDT.BASE_HEAP_NAME;
        }
        clauses.add(new Entry(clause, ctx, heapName));
        return this;
    }


    public boolean contains(ClauseHd clause, @Nullable Name heapName) {
        return clauses.stream()
                .anyMatch(it -> it.clauseType.equals(clause) && Objects.equals(it.heap, heapName));
    }

    public boolean removeClauses(ClauseHd clause, @Nullable Name heapName) {
        return clauses
                .removeIf(it -> it.clauseType.equals(clause) && Objects.equals(it.heap, heapName));
    }

    /**
     * Merge clauses of two spec cases. Keep behavior of this one.
     *
     * @param other
     */
    public @NonNull TextualJMLSpecCase merge(@NonNull TextualJMLSpecCase other) {
        TextualJMLSpecCase res = copy();
        res.clauses.addAll(other.clauses);
        return res;
    }

    public @NonNull TextualJMLSpecCase copy() {
        return new TextualJMLSpecCase(this);
    }

    /**
     * Returns the names under which the clauses refer to the parameters of the method.
     *
     * @return the names in parameter order, or {@code null} for the names in the method
     *         declaration
     */
    public @Nullable ImmutableList<String> getParameterNames() {
        return parameterNames;
    }

    /**
     * Sets the names under which the clauses refer to the parameters of the method.
     *
     * @param parameterNames the names in parameter order
     */
    public void setParameterNames(ImmutableList<String> parameterNames) {
        this.parameterNames = parameterNames;
    }

    public void addName(String n) {
        this.name = n;
        // setPosition(n);
    }

    public Behavior getBehavior() {
        return behavior;
    }

    public String getName() {
        return name;
    }

    @Override
    public String toString() {
        return "TextualJMLSpecCase{" + "behavior=" + behavior + ", clauses=" + clauses
            + ", modifiers=" + modifiers + ", name='" + name + '\'' + '}';
    }


    // region legacy api
    public void addRequires(JmlAst label) {
        addClause(REQUIRES, label);
    }

    /**
     * An abbreviation is a short-name for a term. Currently unused during the JML translation.
     * A relict from older days ({@link #getAbbreviations()}.
     *
     * @param typeName name of the type
     * @param abbrevName the short-representation of the term
     * @param abbreviatedTerm the term to be abbreviated.
     */
    public record Abbreviation(JmlAst typeName,
            JmlAst abbrevName,
            JmlAst abbreviatedTerm) {
    }

    public Abbreviation[] getAbbreviations() {
        /* weigl: prepare for future use of generated abbreviations from JML specifications */
        return new Abbreviation[0];
    }

    public ImmutableList<JmlAst> getInfFlowSpecs() {
        return getList(INFORMATION_FLOW);
    }

    public ImmutableList<JmlAst> getReturns() {
        return getList(RETURNS);
    }

    public ImmutableList<JmlAst> getContinues() {
        return getList(CONTINUES);
    }

    public ImmutableList<JmlAst> getBreaks() {
        return getList(BREAKS);
    }

    public ImmutableList<JmlAst> getDiverges() {
        return getList(DIVERGES);
    }

    public ImmutableList<JmlAst> getMeasuredBy() {
        return getList(MEASURED_BY);
    }

    public ImmutableList<JmlAst> getSignalsOnly() {
        return getList(SIGNALS_ONLY);
    }

    public ImmutableList<JmlAst> getRequires() {
        return getList(REQUIRES);
    }

    private ImmutableList<JmlAst> getList(Object key) {
        List<JmlAst> seq =
            clauses.stream().filter(it -> it.clauseType.equals(key)).map(it -> it.ctx)
                    .collect(Collectors.toList());
        return ImmutableList.fromList(seq);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<JmlAst> getAssignable() {
        return getList(ASSIGNABLE);
    }

    public ImmutableList<JmlAst> getEnsures() {
        return getList(ENSURES);
    }

    public ImmutableList<JmlAst> getSignals() {
        return getList(SIGNALS);
    }
    // endregion

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (!(o instanceof TextualJMLSpecCase that)) {
            return false;
        }
        return getBehavior() == that.getBehavior() && clauses.equals(that.clauses)
                && Objects.equals(parameterNames, that.parameterNames);
    }

    @Override
    public int hashCode() {
        return Objects.hash(getBehavior(), clauses, parameterNames);
    }
}
