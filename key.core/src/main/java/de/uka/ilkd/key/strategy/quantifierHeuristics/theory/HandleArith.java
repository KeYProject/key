/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.theory;

import de.uka.ilkd.key.java.ServiceCaches;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.rule.metaconstruct.arith.JPolynomial;

import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;
import org.key_project.util.GenerationalCache;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;

import static de.uka.ilkd.key.logic.equality.IrrelevantTermLabelsProperty.IRRELEVANT_TERM_LABELS_PROPERTY;

/**
 * This class is used to prove some simple arithmetic problem which are {@code a==b}, {@code a>=b},
 * {@code a<=b}; Besides it can be used to prove that {@code a>=b} or {@code a<=b} by
 * knowing that {@code c>=d} or {@code c<=d;}
 *
 */
@NullMarked
class HandleArith {

    private HandleArith() {}

    /** The operator of {@code t} after stripping leading negations. */
    private static Operator strippedOp(JTerm t) {
        Operator op = t.op();
        while (op == Junctor.NOT) {
            t = t.sub(0);
            op = t.op();
        }
        return op;
    }

    /** Whether {@code t} (ignoring leading negations) is an integer {@code >=} or {@code <=}. */
    private static boolean isArithComparison(JTerm t, IntegerLDT ig) {
        final Operator op = strippedOp(t);
        return op == ig.getGreaterOrEquals() || op == ig.getLessOrEquals()
                || op == ig.getLessThan() || op == ig.getGreaterThan();
    }

    /**
     * try to prove atom by using polynomial
     *
     * @param problem
     * @return <code>trueT</code> if if formu is proved to true, <code>falseT</code> if false, and
     *         <code>problem</code> if it cann't be proved.
     */
    public static JTerm provedByArith(JTerm problem, Services services) {
        return provedByArith(problem, services.getTypeConverter().getIntegerLDT(), services);
    }

    /**
     * The variant of {@link #provedByArith(JTerm, Services)} taking the integer theory, which
     * one decision consults several times.
     */
    static JTerm provedByArith(JTerm problem, IntegerLDT integerLDT, Services services) {
        if (!isArithComparison(problem, integerLDT) && strippedOp(problem) != Equality.EQUALS) {
            // neither an (in)equality nor an equality: formatArithTerm yields false and
            // provedArithEqual returns the problem unchanged -- bail before locking the cache.
            return problem;
        }
        final GenerationalCache<JTerm, JTerm> provedByArithCache =
            services.getCaches().getProvedByArithFstCache();
        // ConcurrentLruCache is internally synchronized; get/put are individually atomic, so no
        // external lock is needed (the get and put here are already separate critical sections --
        // two racing misses may both compute and put, last write wins, exactly as before).
        JTerm result = provedByArithCache.get(problem);
        if (result != null) {
            return result;
        }

        TermBuilder tb = services.getTermBuilder();

        final JTerm trueT = tb.tt();
        final JTerm falseT = tb.ff();

        final JTerm arithTerm = formatArithTerm(problem, tb, integerLDT, services.getCaches());
        if (arithTerm.equalsModProperty(falseT, IRRELEVANT_TERM_LABELS_PROPERTY)) {
            result = provedArithEqual(problem, tb, services);
            putInTermCache(provedByArithCache, problem, result);
            return result;
        }
        Polynomial poly1 = JPolynomial.create(arithTerm.sub(0), services);
        Polynomial poly2 = JPolynomial.create(arithTerm.sub(1), services);

        if (poly2.valueLeq(poly1)) {
            putInTermCache(provedByArithCache, problem, trueT);
            return trueT;
        }
        if (poly1.valueLess(poly2)) {
            putInTermCache(provedByArithCache, problem, falseT);
            return falseT;
        }
        putInTermCache(provedByArithCache, problem, problem);
        return problem;
    }



    private static void putInTermCache(final GenerationalCache<JTerm, JTerm> provedByArithCache,
            final JTerm key, final JTerm value) {
        provedByArithCache.putIfAbsent(key, value);
    }

    /**
     * @param problem
     * @return true if atom.sub(0) is euqual to atom.sub(1), false if not equal, else return atom
     */
    private static JTerm provedArithEqual(JTerm problem, TermBuilder tb, Services services) {
        final JTerm trueT = tb.tt();
        final JTerm falseT = tb.ff();

        boolean temp = true;
        JTerm pro = problem;
        Operator op = pro.op();
        // may be here we should check wehre sub0 and sub1 is integer.
        while (op == Junctor.NOT) {
            pro = pro.sub(0);
            op = pro.op();
            temp = !temp;
        }
        if (op == Equality.EQUALS) {
            JTerm sub0 = pro.sub(0);
            JTerm sub1 = pro.sub(1);
            Polynomial poly1 = JPolynomial.create(sub0, services);
            Polynomial poly2 = JPolynomial.create(sub1, services);
            boolean gt = poly2.valueLeq(poly1);
            boolean lt = poly1.valueLeq(poly2);
            if (gt && lt) {
                return temp ? trueT : falseT;
            }
            if (gt || lt) {
                return temp ? falseT : trueT;
            }
        }
        return problem;
    }


    /**
     * Try to prove problem by know that axiom is true. The idea is that we know a>=b(axiom),we want
     * to prove c>=d(problem). It is enough to prove that c+b>=a+d which means c>=d is true. or we
     * prove that !(c>=d) which is d>=c+1 is true. This means c>= d is false;
     *
     * @param problem
     * @param axiom
     * @return trueT if true, falseT if false, and atom if can't be prove;
     */
    public static JTerm provedByArith(JTerm problem, JTerm axiom, Services services) {
        return provedByArith(problem, axiom, services.getTypeConverter().getIntegerLDT(),
            services);
    }

    /**
     * The variant of {@link #provedByArith(JTerm, JTerm, Services)} taking the integer theory,
     * which one decision consults several times.
     */
    static JTerm provedByArith(JTerm problem, JTerm axiom, IntegerLDT integerLDT,
            Services services) {
        if (!isArithComparison(problem, integerLDT) || !isArithComparison(axiom, integerLDT)) {
            // not an arithmetic implication: formatArithTerm would yield false for one side and
            // this method returns the unproved problem -- bail before allocating the key and
            // taking the cache lock.
            return problem;
        }
        final Pair<JTerm, JTerm> key = new Pair<>(problem, axiom);
        final GenerationalCache<Pair<JTerm, JTerm>, JTerm> provedByArithCache =
            services.getCaches().getProvedByArithSndCache();
        JTerm result = provedByArithCache.get(key);
        if (result != null) {
            return result;
        }

        final TermBuilder tb = services.getTermBuilder();
        final ServiceCaches caches = services.getCaches();

        final JTerm cd = formatArithTerm(problem, tb, integerLDT, caches);
        final JTerm ab = formatArithTerm(axiom, tb, integerLDT, caches);
        final JTerm trueT = tb.tt();
        final JTerm falseT = tb.ff();

        if (cd.op() == Junctor.FALSE || ab.op() == Junctor.FALSE) {
            provedByArithCache.putIfAbsent(key, problem);
            return problem;
        }
        Function addfun = integerLDT.getAdd();
        JTerm arithTerm =
            tb.geq(tb.func(addfun, cd.sub(0), ab.sub(1)), tb.func(addfun, ab.sub(0), cd.sub(1)));
        JTerm res = provedByArith(arithTerm, services);
        if (res.op() == Junctor.TRUE) {
            provedByArithCache.putIfAbsent(key, trueT);
            return trueT;
        }
        JTerm t0 = formatArithTerm(tb.not(problem), tb, integerLDT, caches);
        arithTerm =
            tb.geq(tb.func(addfun, t0.sub(0), ab.sub(1)), tb.func(addfun, ab.sub(0), t0.sub(1)));
        res = provedByArith(arithTerm, services);
        if (res.op() == Junctor.TRUE) {
            provedByArithCache.putIfAbsent(key, falseT);
            return falseT;
        }
        provedByArithCache.putIfAbsent(key, problem);
        return problem;
    }


    /**
     * Format literal to a form of "geq",linke a>=b;For example, a <=b to b>=a;a>b to a>=b+1;!(a>=b)
     * to b>=a+1..
     *
     * @param problem
     * @return falseT if <code>term</code>'s operator is not >= or <=
     */
    private static JTerm formatArithTerm(final JTerm problem, TermBuilder tb, IntegerLDT ig,
            ServiceCaches caches) {
        final GenerationalCache<JTerm, JTerm> formattedTermCache = caches.getFormattedTermCache();
        JTerm pro = formattedTermCache.get(problem);
        if (pro != null) {
            return pro;
        }

        pro = problem;
        Operator op = pro.op();
        boolean opNot = false;
        while (op == Junctor.NOT) {
            opNot = !opNot;
            pro = pro.sub(0);
            op = pro.op();
        }
        final Function geq = ig.getGreaterOrEquals();
        final Function leq = ig.getLessOrEquals();
        final Function lt = ig.getLessThan();
        final Function gt = ig.getGreaterThan();
        final Function add = ig.getAdd();
        final JTerm falseT = tb.ff();

        // A strict comparison is rewritten to a non-strict one over the integers (a < b becomes
        // a <= b - 1), so that all four comparisons reduce to the same >= form and can be
        // compared as polynomials. sub(0) and sub(1) are the two compared terms.
        if (op == geq) {
            if (opNot) {
                pro = tb.geq(pro.sub(1), tb.func(add, pro.sub(0), ig.one()));
            }
        } else if (op == leq) {
            if (opNot) {
                pro = tb.geq(pro.sub(0), tb.func(add, pro.sub(1), ig.one()));
            } else {
                pro = tb.geq(pro.sub(1), pro.sub(0));
            }
        } else if (op == lt) {
            // a < b is b >= a + 1; its negation is a >= b
            if (opNot) {
                pro = tb.geq(pro.sub(0), pro.sub(1));
            } else {
                pro = tb.geq(pro.sub(1), tb.func(add, pro.sub(0), ig.one()));
            }
        } else if (op == gt) {
            // a > b is a >= b + 1; its negation is b >= a
            if (opNot) {
                pro = tb.geq(pro.sub(1), pro.sub(0));
            } else {
                pro = tb.geq(pro.sub(0), tb.func(add, pro.sub(1), ig.one()));
            }
        } else {
            pro = falseT;
        }

        putInTermCache(formattedTermCache, problem, pro);
        return pro;
    }

}
