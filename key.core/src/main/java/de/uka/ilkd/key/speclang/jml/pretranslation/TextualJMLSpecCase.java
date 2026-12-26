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
import de.uka.ilkd.key.speclang.njml.LabeledParserRuleContext;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.ParserRuleContext;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.*;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.*;

/**
 * A JML specification case (i.e., more or less an operation contract) in textual form. Is also used
 * for block contracts.
 */
@NullMarked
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

    public ImmutableList<LabeledParserRuleContext> getRequiresFree(Name toString) {
        return getList(REQUIRES_FREE, toString);
    }

    public ImmutableList<LabeledParserRuleContext> getEnsuresFree(Name toString) {
        return getList(ENSURES_FREE, toString);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<LabeledParserRuleContext> getAssignableFree(Name toString) {
        return getList(ASSIGNABLE_FREE, toString);
    }

    private ImmutableList<LabeledParserRuleContext> getList(@NonNull ClauseHd clause,
            @NonNull Name heap) {
        List<LabeledParserRuleContext> seq =
            clauses.stream().filter(it -> it.clauseType.equals(clause))
                    .filter(it -> Objects.equals(it.heap, heap)).map(it -> it.ctx)
                    .collect(Collectors.toList());
        return ImmutableList.fromList(seq);
    }

    public ImmutableList<LabeledParserRuleContext> getAccessible(Name heap) {
        return getList(ACCESSIBLE, heap);
    }

    public ImmutableList<LabeledParserRuleContext> getAxioms(Name heap) {
        return getList(AXIOMS, heap);
    }

    public ImmutableList<LabeledParserRuleContext> getEnsures(Name heap) {
        return getList(ENSURES, heap);
    }

    public ImmutableList<LabeledParserRuleContext> getRequires(Name heap) {
        return getList(REQUIRES, heap);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<LabeledParserRuleContext> getAssignable(Name heap) {
        return getList(ASSIGNABLE, heap);
    }

    public ImmutableList<LabeledParserRuleContext> getDecreases() {
        return getList(DECREASES);
    }

    public Iterable<ParserRuleContext> getClauses() {
        // first is decorated @Nullable although the constructor already validated it; the guard
        // below never triggers and keeps the collection free of nulls.
        final List<ParserRuleContext> result = new ArrayList<>();
        for (Entry it : clauses) {
            final @Nullable ParserRuleContext clause = it.ctx.first;
            if (clause != null) {
                result.add(clause);
            }
        }
        return result;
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
        final LabeledParserRuleContext ctx;
        final @Nullable Name heap;

        Entry(Object clauseType, LabeledParserRuleContext ctx, @Nullable Name heap) {
            this.clauseType = clauseType;
            this.ctx = ctx;
            this.heap = heap;
        }

        Entry(Object clauseType, LabeledParserRuleContext ctx) {
            this(clauseType, ctx, null);
        }
    }

    public TextualJMLSpecCase addClause(Clause clause, LabeledParserRuleContext ctx) {
        if (clauses.isEmpty()) {
            setPosition(ctx);
        }
        clauses.add(new Entry(clause, ctx));
        return this;
    }

    public TextualJMLSpecCase addClause(ClauseHd clause, LabeledParserRuleContext ctx) {
        return addClause(clause, null, ctx);
    }

    public TextualJMLSpecCase addClause(ClauseHd clause, @Nullable Name heapName,
            LabeledParserRuleContext ctx) {
        if (heapName == null) {
            heapName = HeapLDT.BASE_HEAP_NAME;
        }
        clauses.add(new Entry(clause, ctx, heapName));
        return this;
    }


    public TextualJMLSpecCase addClause(Clause clause, ParserRuleContext ctx) {
        return addClause(clause, new LabeledParserRuleContext(ctx));
    }

    public TextualJMLSpecCase addClause(ClauseHd clause, ParserRuleContext ctx) {
        return addClause(clause, null, new LabeledParserRuleContext(ctx));
    }

    public TextualJMLSpecCase addClause(ClauseHd clause, @Nullable Name heapName,
            ParserRuleContext ctx) {
        return addClause(clause, heapName, new LabeledParserRuleContext(ctx));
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

    public @Nullable String getName() {
        return name;
    }

    @Override
    public String toString() {
        return "TextualJMLSpecCase{" + "behavior=" + behavior + ", clauses=" + clauses
            + ", modifiers=" + modifiers + ", name='" + name + '\'' + '}';
    }


    // region legacy api
    public void addRequires(LabeledParserRuleContext label) {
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
    public record Abbreviation(LabeledParserRuleContext typeName,
            LabeledParserRuleContext abbrevName,
            LabeledParserRuleContext abbreviatedTerm) {
    }

    public Abbreviation[] getAbbreviations() {
        /* weigl: prepare for future use of generated abbreviations from JML specifications */
        return new Abbreviation[0];
    }

    public ImmutableList<LabeledParserRuleContext> getInfFlowSpecs() {
        return getList(INFORMATION_FLOW);
    }

    public ImmutableList<LabeledParserRuleContext> getReturns() {
        return getList(RETURNS);
    }

    public ImmutableList<LabeledParserRuleContext> getContinues() {
        return getList(CONTINUES);
    }

    public ImmutableList<LabeledParserRuleContext> getBreaks() {
        return getList(BREAKS);
    }

    public ImmutableList<LabeledParserRuleContext> getDiverges() {
        return getList(DIVERGES);
    }

    public ImmutableList<LabeledParserRuleContext> getMeasuredBy() {
        return getList(MEASURED_BY);
    }

    public ImmutableList<LabeledParserRuleContext> getSignalsOnly() {
        return getList(SIGNALS_ONLY);
    }

    public ImmutableList<LabeledParserRuleContext> getRequires() {
        return getList(REQUIRES);
    }

    private ImmutableList<LabeledParserRuleContext> getList(Object key) {
        List<LabeledParserRuleContext> seq =
            clauses.stream().filter(it -> it.clauseType.equals(key)).map(it -> it.ctx)
                    .collect(Collectors.toList());
        return ImmutableList.fromList(seq);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<LabeledParserRuleContext> getAssignable() {
        return getList(ASSIGNABLE);
    }

    public ImmutableList<LabeledParserRuleContext> getEnsures() {
        return getList(ENSURES);
    }

    public ImmutableList<LabeledParserRuleContext> getSignals() {
        return getList(SIGNALS);
    }
    // endregion

    @Override
    public boolean equals(@Nullable Object o) {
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
