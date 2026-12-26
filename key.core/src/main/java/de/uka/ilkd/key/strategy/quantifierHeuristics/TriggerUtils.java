/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Iterator;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.logic.op.Quantifier;

import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;

@NullMarked
public class TriggerUtils {

    /**
     * remove all the quantifiable variable bounded in the top level of a given formula.
     */
    public static Term discardQuantifiers(Term qterm) {
        Term t = qterm;
        while (t.op() instanceof Quantifier) {
            t = t.sub(0);
        }
        return t;
    }

    /**
     * @return set of terms that are that the term splite d through the operator <code>op</code>
     */
    public static Iterator<Term> iteratorByOperator(Term term, Operator op) {
        return setByOperator(term, op).iterator();
    }

    public static ImmutableSet<Term> setByOperator(Term term, Operator op) {
        if (term.op() == op) {
            return setByOperator(term.sub(0), op).union(setByOperator(term.sub(1), op));
        }
        return DefaultImmutableSet.<Term>nil().add(term);
    }


    /**
     *
     * @param set0
     * @param set1
     * @return a set of quantifiableVariable which are belonged to both set0 and set1 have
     */
    public static ImmutableSet<QuantifiableVariable> intersect(
            ImmutableSet<? extends QuantifiableVariable> set0,
            ImmutableSet<? extends QuantifiableVariable> set1) {
        ImmutableSet<QuantifiableVariable> res = DefaultImmutableSet.nil();
        if (!set0.isEmpty() && !set1.isEmpty()) {
            for (QuantifiableVariable element : set0) {
                if (set1.contains(element)) {
                    res = res.add(element);
                }
            }
        }
        return res;
    }

    public static ImmutableSet<QuantifiableVariable> intersect(
            ImmutableSet<? extends QuantifiableVariable> set0,
            ImmutableSet<? extends QuantifiableVariable> set1,
            ImmutableSet<? extends QuantifiableVariable> set2) {

        final int size0 = set0.size();
        final int size1 = set1.size();
        final int size2 = set2.size();

        if (size0 == 0 || size1 == 0 || size2 == 0) {
            return DefaultImmutableSet.nil();
        }

        // Intersect the two smaller sets first (smaller intermediate result), leaving the largest
        // set for the outer intersection. The three-way result is order-independent, so this only
        // affects work, not the outcome.
        if (size0 < size2 && size1 < size2) {
            return intersect(intersect(set0, set1), set2);
        } else if (size0 < size1 && size2 < size1) {
            return intersect(intersect(set0, set2), set1);
        } else {
            return intersect(intersect(set1, set2), set0);
        }
    }

    /**
     * Discards the leading negations of a literal and returns the term below them. For example,
     * the result for {@code !!(a = b)} is {@code a = b}.
     */
    public static JTerm discardNegations(JTerm literal) {
        JTerm result = literal;
        while (result.op() == Junctor.NOT) {
            result = result.sub(0);
        }
        return result;
    }

    /** Returns whether the literal has an odd number of leading negations. */
    public static boolean isNegated(JTerm literal) {
        boolean negated = false;
        while (literal.op() == Junctor.NOT) {
            negated = !negated;
            literal = literal.sub(0);
        }
        return negated;
    }

    /**
     * Applies a function to each direct subterm of a term.
     *
     * @param term the term
     * @param function the function
     * @param services access to term construction
     * @return the term with the results as subterms and without term labels, or the term itself
     *         if nothing changed
     */
    static JTerm mapSubterms(JTerm term, UnaryOperator<JTerm> function, Services services) {
        final JTerm[] subs = new JTerm[term.arity()];
        boolean changed = false;
        for (int i = 0; i < subs.length; i++) {
            subs[i] = function.apply(term.sub(i));
            changed |= subs[i] != term.sub(i);
        }
        return changed
                ? services.getTermFactory().createTerm(term.op(), subs, term.boundVars(), null)
                : term;
    }
}
