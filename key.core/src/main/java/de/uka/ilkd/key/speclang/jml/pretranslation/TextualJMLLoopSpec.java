/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.pretranslation;

import java.util.*;
import java.util.stream.Collectors;

import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.speclang.njml.JmlAst;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * A JML loop specification (invariant, assignable clause, decreases clause, ...) in textual form.
 */
public final class TextualJMLLoopSpec extends TextualJMLConstruct {
    private JmlAst variant = null;
    private final ArrayList<Entry> clauses = new ArrayList<>(16);

    public Set<JmlAst> getClauses() {
        return clauses.stream().map(it -> it.ctx).collect(Collectors.toSet());
    }

    /**
     * Heap-dependent clauses
     * Note that the name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public enum ClauseHd {
        INFORMATION_FLOW, ASSIGNABLE, ASSIGNABLE_FREE, INVARIANT, INVARIANT_FREE
    }

    public TextualJMLLoopSpec(ImmutableList<JMLModifier> modifiers) {
        super(modifiers);
    }

    /*
     * public TextualJMLLoopSpec addClause(Clause clause, JmlAst ctx) {
     * clauses.add(new Entry(clause, ctx)); return this; }
     */

    public TextualJMLLoopSpec addClause(ClauseHd clause, JmlAst ctx) {
        return addClause(clause, null, ctx);
    }

    public TextualJMLLoopSpec addClause(ClauseHd clause, @Nullable Name heapName,
            JmlAst ctx) {
        if (heapName == null) {
            heapName = HeapLDT.BASE_HEAP_NAME;
        }
        if (clauses.isEmpty()) {
            setPosition(ctx);
        }
        clauses.add(new Entry(clause, ctx, heapName));
        return this;
    }

    public void setVariant(JmlAst ps) {
        assert variant == null;
        variant = ps;
        setPosition(ps);
    }

    private ImmutableList<JmlAst> getList(Object key) {
        final List<JmlAst> seq =
            clauses.stream().filter(it -> it.clauseType.equals(key)).map(it -> it.ctx)
                    .collect(Collectors.toList());
        return ImmutableList.fromList(seq);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<JmlAst> getAssignable() {
        return getList(ClauseHd.ASSIGNABLE);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public Map<String, ImmutableList<JmlAst>> getAssignables() {
        return getMap(ClauseHd.ASSIGNABLE);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public Map<String, ImmutableList<JmlAst>> getAssignablesInit() {
        return getMapInit(ClauseHd.ASSIGNABLE);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public ImmutableList<JmlAst> getAssignableFree() {
        return getList(ClauseHd.ASSIGNABLE_FREE);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public Map<String, ImmutableList<JmlAst>> getAssignablesFree() {
        return getMap(ClauseHd.ASSIGNABLE_FREE);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    public Map<String, ImmutableList<JmlAst>> getAssignablesFreeInit() {
        return getMapInit(ClauseHd.ASSIGNABLE_FREE);
    }

    public ImmutableList<JmlAst> getInfFlowSpecs() {
        return getList(ClauseHd.INFORMATION_FLOW);
    }

    public Map<String, ImmutableList<JmlAst>> getInvariants() {
        return getMap(ClauseHd.INVARIANT);
    }

    private Map<String, ImmutableList<JmlAst>> getMapInit(ClauseHd clause) {
        Name defaultHeap = HeapLDT.BASE_HEAP_NAME;
        Map<String, ImmutableList<JmlAst>> map = new HashMap<>();
        for (Entry entry : clauses) {
            if (clause.equals(entry.clauseType)) {
                String h = (entry.heap != null ? entry.heap : defaultHeap).toString();
                ImmutableList<JmlAst> l =
                    map.getOrDefault(h, ImmutableList.nil());
                map.put(h, l.append(entry.ctx));
            }
        }

        for (Name h : HeapLDT.VALID_HEAP_NAMES) {
            if (!map.containsKey(h.toString())) {
                map.put(h.toString(), ImmutableList.nil());
            }
        }
        return map;
    }

    private Map<String, ImmutableList<JmlAst>> getMap(ClauseHd clause) {
        Name defaultHeap = HeapLDT.BASE_HEAP_NAME;
        Map<String, ImmutableList<JmlAst>> map = new HashMap<>();
        for (Entry entry : clauses) {
            if (clause.equals(entry.clauseType)) {
                String h = (entry.heap != null ? entry.heap : defaultHeap).toString();
                ImmutableList<JmlAst> l =
                    map.getOrDefault(h, ImmutableList.nil());
                map.put(h, l.append(entry.ctx));
            }
        }

        for (Name h : HeapLDT.VALID_HEAP_NAMES) {
            if (!map.containsKey(h.toString())) {
                map.put(h.toString(), ImmutableList.nil());
            }
        }
        return map;
    }

    public Map<String, ImmutableList<JmlAst>> getFreeInvariants() {
        return getMap(ClauseHd.INVARIANT_FREE);
    }

    public JmlAst getVariant() {
        return variant;
    }

    /*
     * @Override public String toString() { StringBuffer sb = new StringBuffer();
     * Iterator<JmlAst> it;
     *
     * for (Name heap : HeapLDT.VALID_HEAP_NAMES) { it = invariants.get(heap.toString()).iterator();
     * while (it.hasNext()) { sb.append("invariant<" + heap + ">: " + it.next() + "\n"); } } for
     * (Name heap : HeapLDT.VALID_HEAP_NAMES) { it = freeInvariants.get(heap.toString()).iterator();
     * while (it.hasNext()) { sb.append("free invariant<" + heap + ">: " + it.next() + "\n"); } }
     * for (Name heap : HeapLDT.VALID_HEAP_NAMES) { it =
     * modifiables.get(heap.toString()).iterator(); while (it.hasNext()) { sb.append("modifiable<" +
     * heap + ">: " + it.next() + "\n"); } } for (Name heap : HeapLDT.VALID_HEAP_NAMES) { it =
     * infFlowSpecs.iterator(); while (it.hasNext()) { sb.append("determines<" + heap + ">: " +
     * it.next() + "\n"); } } if (variant != null) { sb.append("decreases: " + variant); }
     *
     * return sb.toString(); }
     */


    @Override
    public String toString() {
        return "TextualJMLLoopSpec{" + "variant=" + variant + ", clauses=" + clauses + '}';
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (o == null || getClass() != o.getClass()) {
            return false;
        }
        TextualJMLLoopSpec that = (TextualJMLLoopSpec) o;
        return variant.equals(that.variant) && clauses.equals(that.clauses);
    }

    @Override
    public int hashCode() {
        return Objects.hash(variant, clauses);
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
}
