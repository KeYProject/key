/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.BooleanLDT;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.ldt.LocSetLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.logic.op.ParametricFunctionInstance;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning.LiteralDecision;

import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.GenerationalCache;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Rewrites terms with the formulas of a sequent. A term in normal form (see {@link #normalize}) is
 * rewritten as follows:
 * <ul>
 * <li>A term is replaced by the right-hand side of an equation of the antecedent whose left-hand
 * side it is, for example {@code self.size} by {@code 3} if the antecedent contains
 * {@code self.size = 3}.</li>
 * <li>A formula is replaced by true if the antecedent contains it, and by false if the succedent
 * contains it.</li>
 * <li>An atomic formula is replaced by true or false if a theory of the profile proves or refutes
 * it (see {@link TheoryReasoning}). For an inequality, the theory may also use one inequality of
 * the antecedent, or the negation of one inequality of the succedent, as an assumption.</li>
 * <li>In a select term, the store, anon and create terms at the top of its heap that cannot change
 * the value at its location are removed. A heap constant that an equation of the antecedent defines
 * is replaced by its definition if this removes such a term (see
 * {@link #removeChangesFromSelect}).</li>
 * </ul>
 */
@NullMarked
final class SequentRewriter {
    private final Services services;
    private final TermBuilder tb;
    private final IntegerTerms numbers;
    private final HeapLDT heapLDT;
    private final LocSetLDT locSetLDT;
    private final BooleanLDT booleanLDT;
    private final GenerationalCache<JTerm, JTerm> normalForms;

    /**
     * the right-hand sides of the equations of the antecedent by their left-hand sides, and true or
     * false for the formulas of the antecedent and the succedent
     */
    private final Map<JTerm, JTerm> values = new HashMap<>();
    /**
     * for each heap constant that an equation of the antecedent defines, the defining term, such as
     * {@code anon(heap, s, h)} for {@code heapAfter_m} after a method call
     */
    private final Map<JTerm, JTerm> heapDefinitions = new HashMap<>();
    /**
     * the inequalities of the antecedent and the negations of the inequalities of the succedent
     */
    private final List<JTerm> inequalities = new ArrayList<>();

    SequentRewriter(Sequent sequent, GenerationalCache<JTerm, JTerm> normalForms,
            Services services) {
        this.services = services;
        this.normalForms = normalForms;
        tb = services.getTermBuilder();
        numbers = new IntegerTerms(services);
        heapLDT = Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT");
        locSetLDT = services.getTypeConverter().getLocSetLDT();
        booleanLDT = services.getTypeConverter().getBooleanLDT();
        for (SequentFormula sequentFormula : sequent.antecedent()) {
            final JTerm formula = normalize((JTerm) sequentFormula.formula());
            values.put(formula, tb.tt());
            if (formula.op() == Equality.EQUALS
                    && formula.sub(0).sort() == heapLDT.targetSort()) {
                heapDefinitions.put(formula.sub(1), formula.sub(0));
            } else if (formula.op() == Equality.EQUALS
                    && formula.sub(1).sort().extendsTrans(formula.sub(0).sort())) {
                values.put(formula.sub(0), formula.sub(1));
            } else if (numbers.getSign(formula.op()) != 0) {
                inequalities.add(formula);
            }
        }
        for (SequentFormula sequentFormula : sequent.succedent()) {
            final JTerm formula = normalize((JTerm) sequentFormula.formula());
            values.put(formula, tb.ff());
            if (numbers.getSign(formula.op()) != 0) {
                inequalities.add(tb.not(formula));
            }
        }
    }

    /**
     * Returns the term after the following replacements in the term and its subterms. The
     * constructor stores the formulas of the sequent in this normal form, so that a term in normal
     * form is found among them.
     * <ul>
     * <li>Labels are removed.</li>
     * <li>A limited observer {@code f$lmtd} is replaced by {@code f}.</li>
     * <li>A cast is removed if the sort of its argument is a subsort of the target sort.</li>
     * <li>An arithmetic term is written as a polynomial with its monomials in a fixed order, so
     * that {@code 1 + x} and {@code x + 1} become the same term.</li>
     * <li>{@code jdiv} and {@code jmod} of two literals are replaced by their values.</li>
     * <li>In a select term, the stores to other fields are removed from the top of the heap (see
     * {@link #normalizeSelect}).</li>
     * </ul>
     */
    JTerm normalize(JTerm term) {
        JTerm result = normalForms.get(term);
        if (result == null) {
            result = computeNormalForm(term);
            normalForms.putIfAbsent(term, result);
        }
        return result;
    }

    private JTerm computeNormalForm(JTerm term) {
        final JTerm[] subs = new JTerm[term.arity()];
        for (int i = 0; i < subs.length; i++) {
            subs[i] = computeNormalForm(term.sub(i));
        }
        return createTerm(ClassAxioms.getUnlimitedOperator(term, services), subs, term);
    }

    private JTerm createTerm(Operator op, JTerm[] subs, JTerm term) {
        if (op instanceof ParametricFunctionInstance function
                && function.getBase() == services.getJavaDLTheory().getCastSymbol(services)
                && subs[0].sort().extendsTrans(term.sort())) {
            return subs[0];
        }
        boolean isChanged = op != term.op() || term.hasLabels();
        for (int i = 0; i < subs.length; i++) {
            isChanged |= subs[i] != term.sub(i);
        }
        final JTerm result = !isChanged ? term
                : services.getTermFactory().createTerm(op, subs, term.boundVars(), null);
        return heapLDT.isSelectOp(op) ? normalizeSelect(result) : numbers.normalize(result);
    }

    /**
     * Removes the stores to other fields from the top of the heap of a select term, and returns the
     * stored value if the heap then stores to the location of the select term. For example,
     * {@code select(store(h, o, g, v), p, f)} becomes {@code select(h, p, f)} if {@code f} and
     * {@code g} are different fields, and {@code select(store(h, p, f, v), p, f)} becomes
     * {@code v}.
     */
    private JTerm normalizeSelect(JTerm term) {
        return createSelect(term, removeStores(term.sub(0), term.sub(2)));
    }

    /**
     * Returns the select term with the given heap, or the stored value if this heap stores to the
     * location of the select term.
     */
    private JTerm createSelect(JTerm term, JTerm heap) {
        if (heap.op() == heapLDT.getStore() && heap.sub(1).equals(term.sub(1))
                && heap.sub(2).equals(term.sub(2))
                && heap.sub(3).sort().extendsTrans(term.sort())) {
            return heap.sub(3);
        }
        return heap == term.sub(0) ? term
                : services.getTermFactory().createTerm(term.op(), heap, term.sub(1), term.sub(2));
    }

    /**
     * Removes the stores at the top of the heap whose field differs from the given field (see
     * {@link #isOtherField}), and returns the remaining heap.
     */
    private JTerm removeStores(JTerm heap, JTerm field) {
        while (heap.op() == heapLDT.getStore() && isOtherField(field, heap.sub(2))) {
            heap = heap.sub(0);
        }
        return heap;
    }

    /**
     * Removes the store, anon and create terms at the top of the heap of a select term that cannot
     * change the value at its location (see {@link #removeChanges}). If the remaining heap is a
     * heap constant that an equation of the antecedent defines, the constant is replaced by its
     * definition if this removes such a term; each definition is used at most once. For example, if
     * the antecedent contains {@code anon(heap, singleton(o, f), a) = h1} and
     * {@code select(heap, p, created) = TRUE}, then {@code select(h1, p, g)} becomes
     * {@code select(heap, p, g)} for a field {@code g} other than {@code f}.
     */
    private JTerm removeChangesFromSelect(JTerm term) {
        if (!heapLDT.isSelectOp(term.op())) {
            return term;
        }
        JTerm result = createSelect(term, removeChanges(term, term.sub(0)));
        final Set<JTerm> resolved = new HashSet<>();
        while (heapLDT.isSelectOp(result.op()) && resolved.add(result.sub(0))) {
            final JTerm definition = heapDefinitions.get(result.sub(0));
            if (definition == null) {
                break;
            }
            final JTerm next = createSelect(result, removeChanges(result, definition));
            if (heapLDT.isSelectOp(next.op()) && next.sub(0) == definition) {
                break;
            }
            result = next;
        }
        return result;
    }

    /**
     * Removes the following terms from the top of the heap as long as there is one; none of them
     * can change the value of {@code select(heap, o, f)}:
     * <ul>
     * <li>a store to a field other than {@code f} (see {@link #isOtherField}),</li>
     * <li>an anon term {@code anon(h, s, a)} such that no location in {@code s} has the field
     * {@code f} (see {@link #isOtherField}), if the antecedent contains
     * {@code select(h, o, created) = TRUE}; never for the field {@code created} (see the taclet
     * {@code selectOfAnon}),</li>
     * <li>a create term {@code create(h, p)}, if the antecedent contains
     * {@code select(h, o, created) = TRUE} and {@code select(h, p, created) = FALSE} (see the
     * taclet {@code selectOfCreate}).</li>
     * </ul>
     */
    private JTerm removeChanges(JTerm term, JTerm heap) {
        final JTerm object = term.sub(1);
        final JTerm field = term.sub(2);
        final Operator trueConst = booleanLDT.getTrueConst();
        final Operator falseConst = booleanLDT.getFalseConst();
        JTerm result = removeStores(heap, field);
        while (result.op() == heapLDT.getAnon() && field.op() != heapLDT.getCreated()
                && isOtherField(field, result.sub(1))
                && getCreatedValue(result.sub(0), object) == trueConst
                || result.op() == heapLDT.getCreate()
                        && getCreatedValue(result.sub(0), object) == trueConst
                        && getCreatedValue(result.sub(0), result.sub(1)) == falseConst) {
            result = removeStores(result.sub(0), field);
        }
        return result;
    }

    /**
     * Returns TRUE or FALSE if the antecedent contains an equation for the created field of the
     * object in the heap, otherwise null.
     */
    private @Nullable Operator getCreatedValue(JTerm heap, JTerm object) {
        final JTerm value = values.get(normalize(tb.select(booleanLDT.targetSort(), heap, object,
            tb.func(heapLDT.getCreated()))));
        return value == null ? null : value.op();
    }

    /**
     * Returns true if the field differs from the other field: both are different field constants,
     * or both are array elements {@code arr(i)} and {@code arr(j)} whose indices differ by a
     * nonzero constant. For a location set built with {@code empty}, {@code singleton},
     * {@code union} and {@code arrayRange}, returns true if the field differs from the field of
     * every location in it; for {@code arrayRange}, only a field constant counts as different.
     */
    private boolean isOtherField(JTerm field, JTerm other) {
        final Operator op = other.op();
        if (op == locSetLDT.getUnion()) {
            return isOtherField(field, other.sub(0)) && isOtherField(field, other.sub(1));
        } else if (op == locSetLDT.getSingleton()) {
            final JTerm location = other.sub(0);
            return location.arity() == 2 && isOtherField(field, location.sub(1));
        } else if (op == locSetLDT.getArrayRange()) {
            return isUnique(field) && field.op() != heapLDT.getArr();
        } else if (op == heapLDT.getArr() && field.op() == op) {
            final BigInteger distance = numbers.getConstantDifference(field.sub(0), other.sub(0));
            return distance != null && distance.signum() != 0;
        }
        return op == locSetLDT.getEmpty() || field.op() != op && isUnique(field) && isUnique(other);
    }

    private static boolean isUnique(JTerm field) {
        return field.op() instanceof Function function && function.isUnique();
    }

    /** Returns the term with the base heap in place of each heap. */
    JTerm replaceHeapsByBaseHeap(JTerm term) {
        if (term.sort() == heapLDT.targetSort()) {
            return tb.getBaseHeap();
        }
        final JTerm[] subs = new JTerm[term.arity()];
        boolean isChanged = false;
        for (int i = 0; i < subs.length; i++) {
            subs[i] = replaceHeapsByBaseHeap(term.sub(i));
            isChanged |= subs[i] != term.sub(i);
        }
        return !isChanged ? term
                : services.getTermFactory().createTerm(term.op(), subs, term.boundVars(), null);
    }

    /**
     * Applies the replacements of the class comment to the term and its subterms, from the
     * innermost subterms outwards. Terms of sort {@code Heap} are not changed.
     *
     * @param isReplaceable selects the terms that may be replaced by their values or, for atomic
     *        formulas, by true or false
     */
    JTerm rewrite(JTerm term, Predicate<JTerm> isReplaceable) {
        if (term.sort() == heapLDT.targetSort()) {
            return term;
        }
        final JTerm[] subs = new JTerm[term.arity()];
        for (int i = 0; i < subs.length; i++) {
            subs[i] = rewrite(term.sub(i), isReplaceable);
        }
        return rewrite(term, subs, isReplaceable);
    }

    /**
     * Rewrites a term whose subterms are already rewritten:
     * <ul>
     * <li>A junctor with an operand true or false is replaced as in {@link TermBuilder}, for
     * example {@code true & x} by {@code x} and {@code x -> false} by {@code !x}.</li>
     * <li>A conditional term with the condition true or false is replaced by the corresponding
     * branch.</li>
     * <li>Any other term is created in normal form, and the store, anon and create terms that
     * cannot change the value of a select term are removed from its heap (see
     * {@link #removeChangesFromSelect}). If {@code isReplaceable} holds for the result, it is
     * replaced by its value, or an atomic formula by the result of {@link #decide}.</li>
     * </ul>
     */
    JTerm rewrite(JTerm term, JTerm[] subs, Predicate<JTerm> isReplaceable) {
        final Operator op = term.op();
        if (op == Junctor.NOT) {
            return tb.not(subs[0]);
        } else if (op == Junctor.AND) {
            return tb.and(subs[0], subs[1]);
        } else if (op == Junctor.OR) {
            return tb.or(subs[0], subs[1]);
        } else if (op == Junctor.IMP) {
            return tb.imp(subs[0], subs[1]);
        } else if (op == IfThenElse.IF_THEN_ELSE && subs[0].op() == Junctor.TRUE) {
            return subs[1];
        } else if (op == IfThenElse.IF_THEN_ELSE && subs[0].op() == Junctor.FALSE) {
            return subs[2];
        }
        final JTerm result = removeChangesFromSelect(createTerm(op, subs, term));
        if (!isReplaceable.test(result)) {
            return result;
        }
        final JTerm value = values.get(result);
        return value != null ? value
                : result.sort() == JavaDLTheory.FORMULA && ArgumentAtoms.isAtomic(result)
                        ? decide(result)
                        : result;
    }

    /**
     * Returns true or false if a theory of the profile proves or refutes the formula. For an
     * inequality, the theory may also use one element of {@link #inequalities} as an assumption.
     * Otherwise returns the formula.
     */
    private JTerm decide(JTerm formula) {
        final List<JTerm> known = numbers.getSign(formula.op()) != 0 ? inequalities : List.of();
        for (TheoryReasoning theory : services.getProfile().getTheorySupports(false)) {
            LiteralDecision decision = theory.decideStrippedSelf(formula, services);
            for (int i = 0; decision == LiteralDecision.UNKNOWN && i < known.size(); i++) {
                decision = theory.decideFromAxiom(formula, known.get(i), services);
            }
            if (decision != LiteralDecision.UNKNOWN) {
                return decision == LiteralDecision.PROVED ? tb.tt() : tb.ff();
            }
        }
        return formula;
    }
}
