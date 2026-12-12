/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.WeakHashMap;
import java.util.concurrent.ConcurrentHashMap;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.OriginTermLabel.Origin;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.PrefixTermTacletAppIndexCacheImpl.CacheKey;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.TermTacletAppIndex;
import de.uka.ilkd.key.proof.TermTacletAppIndexCacheSet;
import de.uka.ilkd.key.strategy.CostReuse;
import de.uka.ilkd.key.strategy.IfInstantiationCachePool;
import de.uka.ilkd.key.strategy.feature.AbstractBetaFeature.TermInfo;
import de.uka.ilkd.key.strategy.feature.AppliedRuleAppsNameCache;
import de.uka.ilkd.key.strategy.feature.ObserverDefinition;
import de.uka.ilkd.key.strategy.feature.QueryContract;
import de.uka.ilkd.key.strategy.quantifierHeuristics.ClausesGraph;
import de.uka.ilkd.key.strategy.quantifierHeuristics.TriggersSet;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.Metavariable;

import org.key_project.logic.sort.Sort;
import org.key_project.prover.proof.SessionCaches;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.rules.instantiation.caches.AssumesFormulaInstantiationCache;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Monomial;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;
import org.key_project.util.ConcurrentLruCache;
import org.key_project.util.GenerationalCache;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

/**
 * <p>
 * Instances of this class provides all caches used by an individual {@link Proof} or more precise
 * by its {@link Services}.
 * </p>
 * <p>
 * This is a redesign of the old static caches which were implemented via final static {@link Map}s
 * like
 * {@code private static final Map<CacheKey, TermTacletAppIndex> termTacletAppIndexCache = new ConcurrentLruCache<>(MAX_TERM_TACLET_APP_INDEX_ENTRIES);}.
 * </p>
 * <p>
 * The old idea that memory is reused and shared between multiple {@link Proof}s by static variables
 * is wrong, because in practice it wastes memory. The problem is that cached data structures can
 * become large, especially in case of {@link #getTermTacletAppIndexCache()}. The static cache is
 * filled with these large data structures and not freed even if all {@link Proof}s are disposed
 * ({@link Proof#isDisposed()}). This can fill quickly (about 30 done {@link Proof}s) the whole
 * memory. A new {@link Proof} which does not profit from the cached data structure has then no free
 * memory to live in which makes the whole <b>system unusable slow</b>.
 * </p>
 * <p>
 * The goal of this new design is to avoid all static cache variables and to collect them instead as
 * instance variables in this class. Each {@link Proof} has its own {@link Services} which provides
 * a {@link ServiceCaches} instance to use via {@link Services#getCaches()}. The advantages are:
 * <ul>
 * <li>The cache contains only usable content and nothing from other {@link Proof}s not relevant for
 * the current {@link Proof}.</li>
 * <li>The whole memory is freed when a {@link Proof} is disposed via {@link Proof#dispose()}.</li>
 * <li>Multiple {@link Proof}s at the same time are faster because they can fill the cache up to the
 * fixed limit. Also the user interface profits from it when a user switches between proofs.</li>
 * <li>Even if multiple large {@link Proof}s exist at the same time it seems to be no problem that
 * multiple caches exist.</li>
 * <li>The old behavior in which multiple {@link Proof}s use the same cache can be realized just by
 * using the same {@link ServiceCaches} instance. This can be useful for instance in side
 * proofs.</li>
 * </ul>
 * </p>
 * <p>
 * A proof's goals may be worked on by several worker threads at once, so most of these caches are
 * read and written concurrently. They therefore use {@link ConcurrentLruCache}, which is
 * thread-safe
 * and evicts strictly in least-recently-used order. Exact eviction order matters for any cache
 * whose
 * value could be recomputed to something different, after an eviction, under a different access
 * order; for those, approximate or striped eviction was observed to change proofs. Caches whose
 * value does not depend on access order do not need this. The weak-keyed caches instead stay
 * wrapped in {@link Collections#synchronizedMap}.
 * </p>
 *
 * @author Martin Hentschel
 */
public class ServiceCaches implements SessionCaches {
    /**
     * The maximal number of index entries in {@link #getTermTacletAppIndexCache()}.
     */
    public static final int MAX_TERM_TACLET_APP_INDEX_ENTRIES = 5000;

    /**
     * The cache used by {@link TermTacletAppIndexCacheSet} instances.
     */
    private final Map<CacheKey, TermTacletAppIndex> termTacletAppIndexCache =
        new ConcurrentLruCache<>(MAX_TERM_TACLET_APP_INDEX_ENTRIES);

    /*
     * Table of formulas which could be splitted using the beta rule This is the cache the method
     * "isBetaCandidate" uses
     *
     * keys: Term values: TermInfo
     */
    private final Map<JTerm, TermInfo> betaCandidates =
        new ConcurrentLruCache<>(1000);


    /**
     * Per-proof cache for {@code CostReuse}'s feature-locality classification (taclet -> its
     * reuse-eligibility verdict). Held here, like the other proof-scoped caches, so it is freed
     * with
     * the proof and never shared between proofs with different taclet options. Values are opaque to
     * this class (a {@code CostReuse.Eligibility}, or its ineligible sentinel) to keep this package
     * independent of the strategy package.
     */
    private final Map<Taclet, CostReuse.ConditionalEligibility> costReuseClassificationCache =
        new ConcurrentHashMap<>();

    private final GenerationalCache<org.key_project.logic.Term, Monomial> monomialCache =
        new GenerationalCache<>(5000);

    private final GenerationalCache<org.key_project.logic.Term, Polynomial> polynomialCache =
        new GenerationalCache<>(5000);

    /**
     * a <code>HashMap</code> from <code>Term</code> to <code>TriggersSet</code> uses to cache all
     * created TriggersSets
     */
    private final Map<org.key_project.logic.Term, TriggersSet> triggerSetCache =
        new ConcurrentLruCache<>(1000);

    /**
     * Per-formula operator-occurrence summary for the quantifier instantiation tie-break (which
     * operators occur in a sequent formula, and which at proving polarity). A sequent step
     * replaces few formulas, and the {@link SequentFormula} objects
     * are immutable and shared across the sequents of a branch, so the summary is memoised per
     * formula rather than recomputed per sequent. The value is opaque here (an
     * {@code Instantiation.OccInfo}) to keep this package independent of the strategy package.
     */
    private final Map<SequentFormula, Object> formulaOccurrenceCache =
        new ConcurrentLruCache<>(10000);

    /**
     * Map from <code>Term</code>(allTerm) to <code>ClausesGraph</code>
     */
    private final Map<org.key_project.logic.Term, ClausesGraph> graphCache =
        new ConcurrentLruCache<>(1000);

    /**
     * Cache used by the TermFactory to avoid unnecessary creation of terms
     */
    private final GenerationalCache<JTerm, JTerm> termCache = new GenerationalCache<>(40000);

    /**
     * Cache used by TypeComparisonCondition
     */
    private final Map<Sort, Map<Sort, Boolean>> disjointnessCache =
        Collections.synchronizedMap(new WeakHashMap<>());

    /**
     * Cache used by HandleArith for caching formatted terms
     */
    private final GenerationalCache<JTerm, JTerm> formattedTermCache =
        new GenerationalCache<>(20000);

    /**
     * Caches used bu HandleArith to cache proof results
     */
    private final GenerationalCache<JTerm, JTerm> provedByArithFstCache =
        new GenerationalCache<>(20000);

    private final GenerationalCache<Pair<JTerm, JTerm>, JTerm> provedByArithSndCache =
        new GenerationalCache<>(40000);

    /** Cache used by the exhaustive macro */
    private final Map<Node, PosInOccurrence> exhaustiveMacroCache =
        Collections.synchronizedMap(new WeakHashMap<>());

    /** Cache used by the ifinstantiator */
    private final IfInstantiationCachePool ifInstantiationCache = new IfInstantiationCachePool();

    /** Cache used IfFormulaInstSeq */
    private final AssumesFormulaInstantiationCache assumesFormulaInstantiationCache =
        new AssumesFormulaInstantiationCache();

    /**
     * The definitions of the observers of the proof. A definition depends only on the axioms
     * of the proof, so it does not matter which thread computes it.
     */
    private final Map<IObserverFunction, ObserverDefinition> observerDefinitionCache =
        new ConcurrentHashMap<>();

    /**
     * The properties of the contracts of the queries of the proof. They depend only on the
     * contracts of the proof, so it does not matter which thread computes them.
     */
    private final Map<IProgramMethod, QueryContract> queryContractCache =
        new ConcurrentHashMap<>();

    /**
     * The select terms of a sequent formula. The formulas are immutable and shared by the
     * sequents of a branch, so the terms are collected once per formula. The strategy reads
     * the cache for every formula of a sequent.
     */
    private final GenerationalCache<SequentFormula, List<JTerm>> selectTermsCache =
        new GenerationalCache<>(10000);

    /** applied rule apps name cache */
    private final AppliedRuleAppsNameCache appliedRuleAppsNameCache =
        new AppliedRuleAppsNameCache();

    /** Cache used by EqualityConstraint to speed up meta variable search */
    private final Map<org.key_project.logic.Term, ImmutableSet<Metavariable>> mvCache =
        new ConcurrentLruCache<>(2000);

    /**
     * Cache used by {@link de.uka.ilkd.key.rule.label.OriginTermLabelRefactoring}: the
     * origins of a term and all its subterms. Terms are immutable, so the set never
     * changes for a given term.
     */
    private final Map<JTerm, Set<Origin>> subtermOriginsCache =
        new ConcurrentLruCache<>(20000);


    /**
     * Returns the cache used by {@link TermTacletAppIndexCacheSet} instances.
     *
     * @return The cache used by {@link TermTacletAppIndexCacheSet} instances.
     */
    public final Map<CacheKey, TermTacletAppIndex> getTermTacletAppIndexCache() {
        return termTacletAppIndexCache;
    }

    /**
     * Returns the cache used by
     * {@link de.uka.ilkd.key.rule.label.OriginTermLabelRefactoring}.
     *
     * @return map from a term to the origins of the term and all its subterms
     */
    public final Map<JTerm, Set<Origin>> getSubtermOriginsCache() {
        return subtermOriginsCache;
    }

    public final Map<JTerm, TermInfo> getBetaCandidates() {
        return betaCandidates;
    }

    public final Map<Taclet, CostReuse.ConditionalEligibility> getCostReuseClassificationCache() {
        return costReuseClassificationCache;
    }

    public final GenerationalCache<org.key_project.logic.Term, Monomial> getMonomialCache() {
        return monomialCache;
    }

    public final Map<SequentFormula, Object> getFormulaOccurrenceCache() {
        return formulaOccurrenceCache;
    }

    public final GenerationalCache<org.key_project.logic.Term, Polynomial> getPolynomialCache() {
        return polynomialCache;
    }

    public final Map<org.key_project.logic.Term, TriggersSet> getTriggerSetCache() {
        return triggerSetCache;
    }

    public final Map<org.key_project.logic.Term, ClausesGraph> getGraphCache() {
        return graphCache;
    }

    public final GenerationalCache<JTerm, JTerm> getTermFactoryCache() {
        return termCache;
    }

    public final Map<Sort, Map<Sort, Boolean>> getDisjointnessCache() {
        return disjointnessCache;
    }

    public final GenerationalCache<JTerm, JTerm> getFormattedTermCache() {
        return formattedTermCache;
    }

    public final GenerationalCache<JTerm, JTerm> getProvedByArithFstCache() {
        return provedByArithFstCache;
    }

    public final GenerationalCache<Pair<JTerm, JTerm>, JTerm> getProvedByArithSndCache() {
        return provedByArithSndCache;
    }

    public final Map<Node, PosInOccurrence> getExhaustiveMacroCache() {
        return exhaustiveMacroCache;
    }

    public final IfInstantiationCachePool getIfInstantiationCache() {
        return ifInstantiationCache;
    }

    public final AssumesFormulaInstantiationCache getAssumesFormulaInstantiationCache() {
        return assumesFormulaInstantiationCache;
    }

    public final Map<IObserverFunction, ObserverDefinition> getObserverDefinitionCache() {
        return observerDefinitionCache;
    }

    public final Map<IProgramMethod, QueryContract> getQueryContractCache() {
        return queryContractCache;
    }

    public final GenerationalCache<SequentFormula, List<JTerm>> getSelectTermsCache() {
        return selectTermsCache;
    }

    public AppliedRuleAppsNameCache getAppliedRuleAppsNameCache() {
        return appliedRuleAppsNameCache;
    }

    public Map<org.key_project.logic.Term, ImmutableSet<Metavariable>> getMVCache() {
        return mvCache;
    }

}
