/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.strategy.feature.ArgumentAtoms.Arguments;

import org.key_project.logic.op.Operator;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Semisequent;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.VolatileCost;
import org.key_project.util.GenerationalCache;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static de.uka.ilkd.key.strategy.feature.ClassAxioms.getUnlimitedOperator;

/**
 * Returns zero cost if a limited observer term may be unfolded, and infinite cost if it is blocked.
 * The feature applies to the taclets that replace a limited observer by the unlimited one (rule set
 * {@code unlimitObserver}).
 * <p>
 * Unfolding {@code f$lmtd(a)} replaces it by {@code f(a)}, so that the class axiom taclets apply to
 * {@code f(a)}. A term {@code f(b)} has been unfolded on the branch if the taclet of rule set
 * {@code limitObserver}, which adds {@code f$lmtd(b) = f(b)}, has been applied to it.
 * </p>
 *
 * <p>
 * A limited term {@code f$lmtd(a)} is blocked by an unfolded term {@code f(b)} that occurs in the
 * sequent outside heap terms if all of the following hold:
 * </p>
 * <ul>
 * <li>The heap arguments of {@code a} and {@code b} are equal.</li>
 * <li>No integer argument of {@code a} differs from the one of {@code b} by a constant against the
 * direction of the recursion (see {@link Comparison#computeDirection}).</li>
 * <li>An argument that {@code a} and {@code b} share and that is about the differing arguments of
 * {@code a} has the same hash code for {@code b} (see {@link ArgumentAtoms}).</li>
 * <li>For each atomic formula of the sequent about the differing arguments of {@code a}, the same
 * semisequent contains an atomic formula about the differing arguments of {@code b} with the same
 * hash code, or the formula has the hash code of an atomic formula that the class axiom taclets add
 * for {@code f(b)} or for an observer term between {@code f(b)} and {@code f$lmtd(a)} (see
 * {@link Comparison#isBetween}).</li>
 * </ul>
 * <p>
 * Two atomic formulas have the same hash code if they differ only in the ways listed in
 * {@link ArgumentAtoms}, for example {@code o.x > 0} about {@code f(o)} and {@code p.x > 5} about
 * {@code f(p)}. A limited term is not blocked if its recursion ends within a bounded number of
 * unfoldings (see {@link BoundedUnfolding}). Blocking is a heuristic: it can stop an unfolding that
 * a proof needs.
 * </p>
 *
 * <p>
 * A limited term is also blocked if it has already been unfolded itself, or if it contains a
 * variable that is bound outside the term, such as {@code x} in {@code \forall x; f$lmtd(x) > 0}.
 * The taclet of rule set {@code limitObserver} does not apply to such a term, so its unfolding
 * could not be recognised.
 * </p>
 */
// The result depends on the other formulas of the sequent and on the applied rules.
@VolatileCost
@NullMarked
public final class NotBlockedFeature extends BinaryTacletAppFeature {
    public static final Feature INSTANCE = new NotBlockedFeature();

    private NotBlockedFeature() {}

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> p_goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";
        final Goal goal = (Goal) p_goal;
        final JTerm limitedTerm = (JTerm) pos.subTerm();
        return limitedTerm.freeVars().isEmpty() && !isUnfolded(limitedTerm, goal)
                && !new Comparison(limitedTerm, goal).isBlocked();
    }

    /**
     * Returns true if the observer term has already been unfolded on the branch: the taclet of rule
     * set {@code limitObserver} has been applied to its unlimited form {@code f(a)}.
     */
    private static boolean isUnfolded(JTerm observerTerm, Goal goal) {
        final Services services = goal.proof().getServices();
        final SpecificationRepository specRepos = services.getSpecificationRepository();
        final IObserverFunction unlimited =
            specRepos.unlimitObs((IObserverFunction) observerTerm.op());
        final JTerm unlimitedTerm = services.getTermBuilder().func(unlimited,
            observerTerm.subs().toArray(new JTerm[observerTerm.arity()]));
        final AppliedRuleAppsNameCache appliedRuleApps =
            services.getCaches().getAppliedRuleAppsNameCache();
        final int fingerprint = AppliedRuleAppsNameCache.focusFingerprint(unlimitedTerm);
        for (Taclet taclet : specRepos.limitObs(unlimited).second) {
            for (RuleApp applied : appliedRuleApps.get(goal.node(), taclet.name(), fingerprint)) {
                if (isSameTerm(unlimitedTerm, (JTerm) Objects
                        .requireNonNull(applied.posInOccurrence(), "rule app position")
                        .subTerm())) {
                    return true;
                }
            }
        }
        return false;
    }

    static boolean isSameTerm(JTerm a, JTerm b) {
        return a == b || a.labelAgnosticHash() == b.labelAgnosticHash()
                && RENAMING_TERM_PROPERTY.equalsModThisProperty(a, b);
    }

    /** Returns true if the subterm is a proper subterm of the term outside heap terms. */
    static boolean containsProperly(JTerm term, JTerm subterm, Sort heapSort) {
        return term.subs().exists(sub -> sub.sort() != heapSort
                && (isSameTerm(sub, subterm) || containsProperly(sub, subterm, heapSort)));
    }

    /**
     * The observer terms and the atomic formulas of a semisequent.
     *
     * @param observerTerms the observer terms of the semisequent outside heap terms
     * @param byArguments for each compared arguments of an observer term, the atomic formulas of
     *        the semisequent about these arguments (see {@link ArgumentAtoms}), by their hash codes
     */
    private record SemisequentAtoms(Set<JTerm> observerTerms,
            Map<Arguments, Map<Long, JTerm>> byArguments) {
    }

    /**
     * The values that are computed for one sequent and cached with it.
     *
     * @param rewriter rewrites terms with the formulas of the sequent
     * @param axioms for each other term and its compared arguments, the hash codes of
     *        {@link Comparison#getRewrittenAxiomAtomHashes}
     * @param terminating for each limited observer term, whether its recursion ends within the
     *        bounds of {@link BoundedUnfolding}
     */
    private record SequentCacheEntry(SequentRewriter rewriter,
            Map<Pair<JTerm, Arguments>, Set<Long>> axioms, Map<JTerm, Boolean> terminating) {
    }

    /**
     * The caches of {@link NotBlockedFeature} for one proof. A cached value depends only on its
     * key.
     */
    public static final class Cache {
        /**
         * for each formula and compared arguments, the atomic formulas of the formula about the
         * arguments, by their hash codes
         */
        private final GenerationalCache<Pair<JTerm, Arguments>, Map<Long, JTerm>> formulas =
            new GenerationalCache<>(50000);
        /** see {@link Comparison#getHash} */
        private final GenerationalCache<Pair<JTerm, Arguments>, Long> hashes =
            new GenerationalCache<>(50000);
        /** see {@link Comparison#getAxiomAtomHashes} */
        private final GenerationalCache<Pair<JTerm, Arguments>, Set<Long>> axiomAtomHashes =
            new GenerationalCache<>(5000);
        /** see {@link SequentRewriter#normalize} */
        private final GenerationalCache<JTerm, JTerm> normalForms = new GenerationalCache<>(50000);
        /** see {@link Comparison#getNormalFormWithBaseHeap} */
        private final GenerationalCache<JTerm, JTerm> normalFormsWithBaseHeap =
            new GenerationalCache<>(50000);
        /** the values for the 64 most recent semisequents */
        private final GenerationalCache<Semisequent, SemisequentAtoms> semisequents =
            new GenerationalCache<>(64);
        /** the values for the 64 most recent sequents */
        private final GenerationalCache<Sequent, SequentCacheEntry> sequents =
            new GenerationalCache<>(64);
        /** the class axiom taclets of the proof, collected when they are first needed */
        private @Nullable ClassAxioms classAxioms;

        private synchronized ClassAxioms getClassAxioms(Goal goal) {
            if (classAxioms == null) {
                classAxioms = new ClassAxioms(goal);
            }
            return classAxioms;
        }

        private SequentCacheEntry getSequentEntry(Sequent sequent, Services services) {
            SequentCacheEntry result = sequents.get(sequent);
            if (result == null) {
                result = new SequentCacheEntry(new SequentRewriter(sequent, normalForms, services),
                    new ConcurrentHashMap<>(), new ConcurrentHashMap<>());
                sequents.putIfAbsent(sequent, result);
            }
            return result;
        }
    }

    /**
     * Compares a limited observer term with the observer terms that have already been unfolded.
     */
    private static final class Comparison {
        private final JTerm limitedTerm;
        private final Operator observer;
        private final Goal goal;
        private final Sequent sequent;
        private final Services services;
        private final Cache cache;
        private final ClassAxioms classAxioms;
        private final SequentCacheEntry sequentEntry;
        private final SequentRewriter rewriter;
        private final IntegerTerms numbers;
        private final Sort heapSort;
        /** for each argument of the limited term, the result of {@link #computeDirection} */
        private final List<Integer> directions = new ArrayList<>();
        /** for each argument of the limited term, the result of {@link #computeOffset} */
        private final List<BigInteger> offsets = new ArrayList<>();

        Comparison(JTerm limitedTerm, Goal goal) {
            this.limitedTerm = limitedTerm;
            this.goal = goal;
            sequent = goal.sequent();
            services = goal.proof().getServices();
            observer = getUnlimitedOperator(limitedTerm, services);
            cache = services.getCaches().getNotBlockedCache();
            classAxioms = cache.getClassAxioms(goal);
            sequentEntry = cache.getSequentEntry(sequent, services);
            rewriter = sequentEntry.rewriter();
            numbers = new IntegerTerms(services);
            heapSort = Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT")
                    .targetSort();
            for (int i = 0; i < limitedTerm.arity(); i++) {
                directions.add(computeDirection(i));
                offsets.add(computeOffset(i));
            }
        }

        boolean isBlocked() {
            for (Semisequent formulas : List.of(sequent.antecedent(), sequent.succedent())) {
                for (JTerm other : getSemisequentAtoms(formulas).observerTerms()) {
                    if (getUnlimitedOperator(other, services) == observer && isUnfolded(other, goal)
                            && isBlockedBy(other)) {
                        return !sequentEntry.terminating().computeIfAbsent(limitedTerm,
                            term -> new BoundedUnfolding(term, classAxioms, rewriter, services)
                                    .isTerminating());
                    }
                }
            }
            return false;
        }

        /** Returns true if the limited observer term is blocked by the other observer term. */
        private boolean isBlockedBy(JTerm other) {
            final List<Integer> differing = new ArrayList<>();
            final List<Integer> comparedDirections = new ArrayList<>();
            for (int i = 0; i < limitedTerm.arity(); i++) {
                final JTerm argument = limitedTerm.sub(i);
                final int difference = numbers.compare(argument, other.sub(i));
                final int direction = directions.get(i);
                if (!isSameTerm(argument, other.sub(i))) {
                    if (argument.sort() == heapSort || direction * difference < 0) {
                        return false;
                    }
                    differing.add(i);
                }
                comparedDirections.add(direction == 0 ? difference : direction);
            }
            if (differing.isEmpty()) {
                return false;
            }
            final Arguments arguments =
                new Arguments(limitedTerm, differing, comparedDirections, offsets);
            final Arguments otherArguments =
                new Arguments(other, differing, comparedDirections, offsets);
            final Arguments hashArguments =
                new Arguments(getNormalFormWithBaseHeap(limitedTerm), differing, comparedDirections,
                    offsets);
            for (int i = 0; i < limitedTerm.arity(); i++) {
                if (!differing.contains(i) && limitedTerm.sub(i).sort() != heapSort) {
                    final long atom =
                        createArgumentAtoms(arguments).computeHash(limitedTerm.sub(i));
                    if (atom != 0 && atom != createArgumentAtoms(otherArguments)
                            .computeHash(other.sub(i))) {
                        return false;
                    }
                }
            }
            for (Semisequent formulas : List.of(sequent.antecedent(), sequent.succedent())) {
                final Map<Long, JTerm> known = getAtoms(formulas, otherArguments);
                for (var atom : getAtoms(formulas, arguments).entrySet()) {
                    if (!known.containsKey(atom.getKey())
                            && !isAxiomAtom(atom.getValue(), other, arguments, hashArguments)) {
                        return false;
                    }
                }
            }
            return true;
        }

        /**
         * Returns 1 if some recursive call adds a positive constant to the argument and none adds a
         * negative constant, -1 in the opposite case, and 0 otherwise. A recursive call that
         * changes the argument by a term that is not constant is not counted.
         */
        private int computeDirection(int argument) {
            int result = 0;
            for (JTerm occurrence : classAxioms.getAxiomSubterms(limitedTerm).recursive()) {
                final int change =
                    numbers.compare(occurrence.sub(argument), limitedTerm.sub(argument));
                if (result * change < 0) {
                    return 0;
                }
                result = change == 0 ? result : change;
            }
            return result;
        }

        /**
         * Returns the offset of the argument: of the indices in the class axioms that differ from
         * the argument by a constant, the one that lies furthest against the direction of the
         * recursion, as the difference {@code index - argument}. Returns 0 if there is no such
         * index or if the direction is 0. {@link ArgumentAtoms} gives the indices that lie still
         * further against the direction the same hash code as a proper subterm of an argument,
         * because the recursion does not reach them. For example, for
         * {@code sum(i) = i < n ? a[i] + sum(i + 1) : 0} the indices are {@code i} and
         * {@code i + 1}, the offset is 0, and {@code a[i - 1]} gets the same hash code as a proper
         * subterm of {@code i}.
         */
        private BigInteger computeOffset(int argument) {
            final BigInteger sign = BigInteger.valueOf(directions.get(argument));
            BigInteger minimum = null;
            for (final JTerm index : classAxioms.getAxiomSubterms(limitedTerm).indices()) {
                final BigInteger difference =
                    numbers.getConstantDifference(index, limitedTerm.sub(argument));
                if (difference != null) {
                    final BigInteger offset = sign.multiply(difference);
                    if (minimum == null || offset.compareTo(minimum) < 0) {
                        minimum = offset;
                    }
                }
            }
            return (minimum == null ? BigInteger.ZERO : minimum).multiply(sign);
        }

        // ----------------------------------------------------------------------- atomic formulas

        private SemisequentAtoms getSemisequentAtoms(Semisequent formulas) {
            SemisequentAtoms result = cache.semisequents.get(formulas);
            if (result == null) {
                result = new SemisequentAtoms(new LinkedHashSet<>(), new ConcurrentHashMap<>());
                for (SequentFormula formula : formulas) {
                    collectObserverTerms((JTerm) formula.formula(), result.observerTerms());
                }
                cache.semisequents.putIfAbsent(formulas, result);
            }
            return result;
        }

        /** Collects the observer terms outside heap terms. */
        private void collectObserverTerms(JTerm term, Set<JTerm> result) {
            if (term.sort() != heapSort) {
                if (term.op() instanceof IObserverFunction) {
                    result.add(term);
                }
                term.subs().forEach(sub -> collectObserverTerms(sub, result));
            }
        }

        private Map<Long, JTerm> getAtoms(Semisequent formulas, Arguments arguments) {
            return getSemisequentAtoms(formulas).byArguments().computeIfAbsent(arguments, key -> {
                final Map<Long, JTerm> result = new LinkedHashMap<>();
                for (SequentFormula formula : formulas) {
                    result.putAll(getAtoms((JTerm) formula.formula(), arguments));
                }
                return result;
            });
        }

        private Map<Long, JTerm> getAtoms(JTerm formula, Arguments arguments) {
            final var key = new Pair<>(formula, arguments);
            Map<Long, JTerm> result = cache.formulas.get(key);
            if (result == null) {
                result = createArgumentAtoms(arguments).collectAtoms(formula);
                cache.formulas.putIfAbsent(key, result);
            }
            return result;
        }

        /**
         * Returns true if the hash code of the atomic formula is among those of
         * {@link #getAxiomAtomHashes} or {@link #getRewrittenAxiomAtomHashes}.
         *
         * @param hashArguments the compared arguments of the limited term, in normal form with the
         *        base heap in place of each heap (see {@link #getNormalFormWithBaseHeap})
         */
        private boolean isAxiomAtom(JTerm atom, JTerm other, Arguments arguments,
                Arguments hashArguments) {
            final long hash = getHash(atom, hashArguments);
            return getAxiomAtomHashes(other, arguments, hashArguments).contains(hash)
                    || getRewrittenAxiomAtomHashes(other, arguments, hashArguments).contains(hash);
        }

        /**
         * Returns the hash codes of the atomic formulas that the class axiom taclets add for the
         * other term and for the observer terms between it and the limited term (see
         * {@link #isBetween}).
         */
        private Set<Long> getAxiomAtomHashes(JTerm other, Arguments arguments,
                Arguments hashArguments) {
            final var key = new Pair<>(other, arguments);
            Set<Long> result = cache.axiomAtomHashes.get(key);
            if (result == null) {
                final UnaryOperator<JTerm> unchanged = term -> term;
                result = computeHashes(classAxioms.collectAtoms(other,
                    term -> isBetween(term, other, arguments, unchanged)), unchanged,
                    hashArguments);
                cache.axiomAtomHashes.putIfAbsent(key, result);
            }
            return result;
        }

        /**
         * Returns the hash codes of the atomic formulas that the class axiom taclets add for the
         * other term and for the observer terms between it and the limited term, before and after
         * rewriting. The rewriting is {@link SequentRewriter#rewrite} with only terms of object
         * sort replaced by their values, for example {@code o.next} by {@code p} if the antecedent
         * contains {@code o.next = p}. Unlike in {@link #getAxiomAtomHashes}, an observer term also
         * lies between the two terms if its rewritten arguments do.
         */
        private Set<Long> getRewrittenAxiomAtomHashes(JTerm other, Arguments arguments,
                Arguments hashArguments) {
            return sequentEntry.axioms().computeIfAbsent(new Pair<>(other, arguments), key -> {
                final UnaryOperator<JTerm> rewriting =
                    term -> rewriter.rewrite(rewriter.normalize(term), this::isObject);
                final Set<JTerm> atoms = classAxioms.collectAtoms(other,
                    term -> isBetween(term, other, arguments, rewriting));
                final Set<Long> result = computeHashes(atoms, term -> term, hashArguments);
                result.addAll(computeHashes(atoms, rewriting, hashArguments));
                return result;
            });
        }

        private Set<Long> computeHashes(Set<JTerm> atoms, UnaryOperator<JTerm> rewriting,
                Arguments hashArguments) {
            final Set<Long> result = new HashSet<>();
            for (JTerm atom : atoms) {
                final JTerm formula = rewriting.apply(atom);
                result.add(getHash(formula, hashArguments));
                if (numbers.getSign(formula.op()) != 0) {
                    // !(a < b) is b <= a, which has the hash code of b < a
                    result.add(getHash(services.getTermFactory().createTerm(formula.op(),
                        formula.sub(1), formula.sub(0)), hashArguments));
                }
            }
            return result;
        }

        /**
         * Returns true if the observer term {@code g(c)} lies between the other term {@code f(b)}
         * and the limited term {@code f$lmtd(a)}: each object argument of {@code g(c)} that
         * contains a differing argument of {@code b} is also a subterm of an argument of {@code a}
         * or of its normal form, before or after the rewriting. For example, for {@code f(o)} and
         * {@code f$lmtd(o.next.next)}, the term {@code g(o.next)} lies between them, and
         * {@code g(o.prev)} does not.
         *
         * @param rewriting the rewriting of {@link #getRewrittenAxiomAtomHashes}, or the identity
         */
        private boolean isBetween(JTerm term, JTerm other, Arguments arguments,
                UnaryOperator<JTerm> rewriting) {
            return !term.subs().exists(argument -> isObject(argument)
                    && arguments.positions().stream()
                            .anyMatch(i -> contains(argument, other.sub(i)))
                    && !isSubtermOfArgument(argument, arguments.term())
                    && !isSubtermOfArgument(rewriting.apply(argument), arguments.term()));
        }

        /**
         * Returns true if the term is a subterm, outside heap terms, of an argument of the observer
         * term or of the normal form of such an argument.
         */
        private boolean isSubtermOfArgument(JTerm term, JTerm observerTerm) {
            return observerTerm.subs().exists(argument -> contains(argument, term)
                    || contains(rewriter.normalize(argument), term));
        }

        private boolean contains(JTerm term, JTerm subterm) {
            return isSameTerm(term, subterm) || containsProperly(term, subterm, heapSort);
        }

        private boolean isObject(JTerm term) {
            return term.sort().extendsTrans(services.getJavaInfo().objectSort());
        }

        /**
         * Returns the hash code of an atomic formula about the arguments (see
         * {@link ArgumentAtoms}). Each heap in the formula is replaced by the base heap first, so
         * that formulas that differ only in their heaps get the same hash code.
         *
         * @param hashArguments the compared arguments of the limited term, in normal form with the
         *        base heap in place of each heap (see {@link #getNormalFormWithBaseHeap})
         */
        private long getHash(JTerm formula, Arguments hashArguments) {
            final var key = new Pair<>(formula, hashArguments);
            Long result = cache.hashes.get(key);
            if (result == null) {
                result = createArgumentAtoms(hashArguments)
                        .computeHash(getNormalFormWithBaseHeap(formula));
                cache.hashes.putIfAbsent(key, result);
            }
            return result;
        }

        /** Returns the term in normal form with the base heap in place of each heap. */
        private JTerm getNormalFormWithBaseHeap(JTerm term) {
            JTerm result = cache.normalFormsWithBaseHeap.get(term);
            if (result == null) {
                result = rewriter.normalize(rewriter.replaceHeapsByBaseHeap(term));
                cache.normalFormsWithBaseHeap.putIfAbsent(term, result);
            }
            return result;
        }

        private ArgumentAtoms createArgumentAtoms(Arguments arguments) {
            return new ArgumentAtoms(arguments,
                classAxioms.getSymbols(getUnlimitedOperator(arguments.term(), services)), services);
        }
    }
}
