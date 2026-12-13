/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermServices;
import de.uka.ilkd.key.logic.label.TermLabelManager;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.strategy.quantifierHeuristics.constraint.Metavariable;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.ClauseAnalysis;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.ClauseTriggers;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.LiteralTriggers;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TriggerSupport;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Selects and stores the triggers for a quantified formula in prenex conjunctive normal form.
 */
@NullMarked
public class TriggersSet {

    /** The quantified formula in prenex CNF. */
    private final JTerm allTerm;
    /** Whether this set was built with the classic supports; part of the cache decision. */
    private final boolean classic;
    /**
     * The triggers collected while this set is built. A hash set answers the duplicate check in
     * constant time, whereas {@link ImmutableSet#add} scans the elements it already holds, which
     * costs quadratic time in the number of triggers a clause yields. Collection order is kept so
     * {@link #getAllTriggers()} hands out exactly the set repeated adds would have produced.
     */
    private final LinkedHashSet<Trigger> collectedTriggers = new LinkedHashSet<>();
    /** All triggers for the formula, built from the collected ones by the constructor. */
    private final ImmutableSet<Trigger> allTriggers;
    /** Maps each trigger subterm of the formula to its trigger. */
    private final Map<JTerm, UniTrigger> termToTrigger = new LinkedHashMap<>();
    /**
     * The derived triggers each subterm received from the theories, by subterm. The derived
     * triggers depend only on the subterm and its variables, but each provision builds them
     * around fresh metavariables, so a second occurrence of the same subterm in another clause
     * reuses the first occurrence's triggers instead of registering unequal copies.
     */
    private final Map<JTerm, List<JTerm>> derivedTriggersFor = new LinkedHashMap<>();
    /**
     * Hands the supports their metavariables, counted within this set. The set is built from the
     * quantified formula alone, so the same formula always yields the same names, and no two
     * derived triggers share one. See {@link TriggerSupport.MetavariableFactory}.
     */
    private final TriggerSupport.MetavariableFactory metavariableFactory =
        new TriggerSupport.MetavariableFactory() {
            private int created;

            @Override
            public Metavariable fresh(Sort sort) {
                return new Metavariable(new Name("unifier_derived_" + created++), sort);
            }
        };

    /** All universal variables of the formula. */
    private final ImmutableSet<QuantifiableVariable> uniQuantifiedVariables;
    /**
     * Replacement of the bound variables in <code>allTerm</code> with metavariables and constants
     */
    private final Substitution replacementWithMVs;
    /**
     * The theory supports consulted for trigger rejection and provision. Under the classic trigger
     * selection only the classic supports (equality and integer) are kept.
     */
    private final List<? extends TriggerSupport> supports;

    /**
     * The trigger-construction helpers below operate on {@code this} while the receiver is still
     * under initialization (EISOP initialization check); safe here because the fields they
     * populate are assigned in sequence and only read after construction, suppressed with a
     * scoped key.
     */
    @SuppressWarnings("nullness:method.invocation.invalid")
    private TriggersSet(JTerm allTerm, Services services, boolean classic) {
        this.allTerm = allTerm;
        this.classic = classic;
        this.supports = services.getProfile().getTheorySupports(classic);
        replacementWithMVs =
            ReplacerOfQuanVariablesWithMetavariables.createSubstitutionForVars(allTerm, services);
        uniQuantifiedVariables = collectUniversalVariables(allTerm);
        initTriggers(services);
        // Adding to an immutable set prepends, so building it by repeated adds leaves the
        // triggers in the reverse of the order they were collected. Reverse here as well, so
        // the trigger order the strategy sees does not depend on how the set was assembled.
        allTriggers = DefaultImmutableSet
                .fromImmutableList(ImmutableList.fromList(collectedTriggers).reverse());
    }

    static TriggersSet create(JTerm allTerm, Services services) {
        return create(allTerm, services, false);
    }

    static TriggersSet create(JTerm allTerm, Services services, boolean classic) {
        final Map<Term, TriggersSet> triggerSetCache =
            services.getCaches().getTriggerSetCache();
        allTerm = TermLabelManager.removeIrrelevantLabels(allTerm, services);
        TriggersSet trs;

        synchronized (triggerSetCache) {
            trs = triggerSetCache.get(allTerm);
        }

        // A set built under the other trigger option is not reused: the option selects the
        // theory supports, so the triggers differ.
        if (trs == null || trs.classic != classic) {
            // add check whether it is in PCNF
            trs = new TriggersSet(allTerm, services, classic);
            synchronized (triggerSetCache) {
                triggerSetCache.put(allTerm, trs);
            }
        }
        return trs;
    }

    /**
     * @param allterm a quantified formula
     * @return the universal variables bound in the formula
     */
    private ImmutableSet<QuantifiableVariable> collectUniversalVariables(JTerm allterm) {
        final var op = allterm.op();
        if (op == Quantifier.ALL) {
            QuantifiableVariable v = allterm.varsBoundHere(0).get(0);
            return collectUniversalVariables(allterm.sub(0)).add(v);
        }
        if (op == Quantifier.EX) {
            return collectUniversalVariables(allterm.sub(0));
        }
        return DefaultImmutableSet.nil();
    }

    /**
     * Finds the triggers in every clause of the matrix that holds the first quantified variable,
     * and asks the theories for fallback triggers if none of these clauses is covered.
     *
     * The instantiation binds the first variable, so the formula is instantiated exactly if some
     * clause holding that variable has a covering trigger. A clause without one is no gap while
     * another clause covers, since every covering trigger binds the first variable. Only a
     * formula where no clause covers would never be instantiated, and only for it are the
     * fallbacks asked, clause by clause. The cover search runs once more per clause afterwards,
     * so fallbacks that bind only some variables combine into covering multi-triggers.
     */
    private void initTriggers(Services services) {
        final QuantifiableVariable firstVariable = allTerm.varsBoundHere(0).get(0);
        final List<ClauseTriggerFinder> finders = new ArrayList<>();
        final List<ClauseTriggers> selections = new ArrayList<>();
        final var clauses =
            TriggerUtils.iteratorByOperator(TriggerUtils.discardQuantifiers(allTerm), Junctor.AND);
        while (clauses.hasNext()) {
            final var clause = (JTerm) clauses.next();
            // a trigger must contain the first variable of the quantified formula
            if (clause.freeVars().contains(firstVariable)) {
                final ClauseTriggerFinder finder = new ClauseTriggerFinder(clause);
                finders.add(finder);
                selections.add(finder.createTriggers(services));
            }
        }
        if (!anyCovered(selections)) {
            for (int i = 0; i < finders.size(); i++) {
                final ClauseTriggerFinder finder = finders.get(i);
                finder.addFallbackTriggers(selections.get(i), services);
                // A fallback binding only some of the clause's variables is an element. No clause
                // had a cover before, so the search finds only covers that use a fallback.
                finder.buildCoveringMultiTriggers();
            }
        }
    }

    private static boolean anyCovered(List<ClauseTriggers> selections) {
        for (final ClauseTriggers selection : selections) {
            if (selection.covered()) {
                return true;
            }
        }
        return false;
    }

    /**
     * Creates the uni-trigger for a term, or returns the cached one.
     *
     * @param trigger the trigger term
     * @param universalVariables the universal variables the trigger binds
     * @param kind how the trigger is matched
     * @param isElement whether the trigger is an element of a multi-trigger
     * @return the uni-trigger for the term
     */
    private UniTrigger createUniTrigger(JTerm trigger,
            ImmutableSet<QuantifiableVariable> universalVariables, TriggerKind kind,
            boolean isElement, boolean fallback) {
        UniTrigger cached = termToTrigger.get(trigger);
        if (cached == null) {
            cached = new UniTrigger(trigger, universalVariables, kind, isElement, fallback, this);
            termToTrigger.put(trigger, cached);
        }
        return cached;
    }

    /**
     * Creates a multi-trigger from the given elements.
     *
     * @param elements the uni-trigger elements
     * @param clause the clause the multi-trigger belongs to
     * @param clauseVariables the universal variables of the clause
     * @return the multi-trigger
     */
    private Trigger createMultiTrigger(ImmutableSet<Trigger> elements, JTerm clause,
            ImmutableSet<QuantifiableVariable> clauseVariables) {
        return new MultiTrigger(elements, clauseVariables, clause);
    }

    /**
     * Finds the triggers in a clause. From each literal it selects the smallest subterm that is not
     * a variable, contains no propositional connective, is not part of a loop, holds every
     * universal
     * variable of the clause and the first quantified variable, and has no sub-trigger of its own;
     * such a subterm becomes a uni-trigger. A literal that does not hold every universal variable
     * of
     * the clause instead contributes multi-trigger elements, subterms that together cover the
     * clause's variables, from which covering multi-triggers are built.
     */
    private class ClauseTriggerFinder {

        final JTerm clause;
        /** The universal variables of the clause. */
        final ImmutableSet<QuantifiableVariable> clauseVariables;
        /** The uni-trigger elements from which the clause's multi-triggers are built. */
        private ImmutableSet<Trigger> elementsOfMultiTrigger = DefaultImmutableSet.nil();

        public ClauseTriggerFinder(JTerm clause) {
            this.clause = clause;
            clauseVariables =
                TriggerUtils.intersect(this.clause.freeVars(), uniQuantifiedVariables);

        }

        /**
         * The triggers collected for the literal under search, covering ones and elements
         * apart. Filled by registration and read into the literal's {@link LiteralTriggers}.
         */
        private static final class Collected {
            final List<Trigger> covering = new ArrayList<>();
            final List<Trigger> elements = new ArrayList<>();

            void add(Trigger trigger, boolean isElement) {
                (isElement ? elements : covering).add(trigger);
            }

            LiteralTriggers forLiteral(JTerm literal) {
                return new LiteralTriggers(literal, List.copyOf(covering), List.copyOf(elements));
            }
        }

        /**
         * Finds the uni-triggers and multi-trigger elements in each literal of the clause,
         * registers the uni-triggers and builds the covering multi-triggers.
         *
         * @param services access to the theory operators and term construction
         * @return what the selection found, per literal
         */
        public ClauseTriggers createTriggers(Services services) {
            final ClauseAnalysis analysis = analyse(services);
            final List<LiteralTriggers> perLiteral = new ArrayList<>();
            for (final JTerm literal : analysis.literals()) {
                final Collected found = new Collected();
                searchTriggers(literal, null, found, services);
                perLiteral.add(found.forLiteral(literal));
            }
            final boolean multiCovered = buildCoveringMultiTriggers();
            return new ClauseTriggers(analysis, List.copyOf(perLiteral), multiCovered);
        }

        /**
         * Registers the theories' fallback triggers for this clause. Called only when no clause
         * of the formula is covered, see {@link TriggersSet#initTriggers}. Which treatments act
         * on the instances is decided where the instances are recorded, not here: the set is
         * cached per formula and shared by the non-classic treatments. Fallback triggers are not
         * part of the selection value they are asked for.
         */
        private void addFallbackTriggers(ClauseTriggers selection, Services services) {
            final Collected discarded = new Collected();
            for (final TriggerSupport support : supports) {
                for (final JTerm fallback : support.fallbackTriggers(selection, services,
                    metavariableFactory)) {
                    registerUniTrigger(fallback, true, true, discarded);
                }
            }
        }

        /**
         * Reads the clause into the value trigger selection works on: its literals, negations
         * stripped and if-then-else expanded, and its universal variables.
         */
        private ClauseAnalysis analyse(Services services) {
            final List<JTerm> literals = new ArrayList<>();
            final var disjuncts = TriggerUtils.iteratorByOperator(clause, Junctor.OR);
            while (disjuncts.hasNext()) {
                final JTerm disjunct = (JTerm) disjuncts.next();
                for (JTerm term : expandIfThenElse(disjunct, services)) {
                    literals.add(term.op() == Junctor.NOT ? term.sub(0) : term);
                }
            }
            return new ClauseAnalysis(clause, clauseVariables, literals);
        }

        /**
         * What the search below one term produced, as the term enclosing it reads it.
         */
        private enum Search {
            /**
             * A registered trigger below the term covers the term's universal variables. No
             * enclosing term needs to become a trigger for them.
             */
            SATISFIED,
            /**
             * No registered trigger below the term covers its universal variables. The
             * enclosing term is the next candidate.
             */
            OPEN
        }

        /**
         * Registers the maximal uni-triggers in the term: the triggers of its subterms if they
         * cover the term's universal variables, otherwise the term itself.
         *
         * A subterm's SATISFIED counts only if the subterm carries every universal variable of
         * this term. Each level checks this against its own variables, so a deep trigger
         * satisfies every term above it exactly as far as the variables reach.
         *
         * @param term a subterm of a literal
         * @param enclosing the term {@code term} is an argument of, null at the top of a literal
         * @param found receives the triggers registered for the literal under search
         * @param services access to the theory operators and term construction
         * @return what the search below {@code term} produced
         */
        private Search searchTriggers(JTerm term, @Nullable JTerm enclosing, Collected found,
                Services services) {
            if (!mightContainTriggers(term)) {
                return Search.OPEN;
            }

            final ImmutableSet<QuantifiableVariable> uniVarsInTerm =
                TriggerUtils.intersect(term.freeVars(), clauseVariables);

            boolean satisfied = false;
            for (int i = 0; i < term.arity(); i++) {
                final JTerm subTerm = term.sub(i);
                final Search below = searchTriggers(subTerm, term, found, services);
                if (below == Search.SATISFIED && uniVarsInTerm.subset(subTerm.freeVars())) {
                    satisfied = true;
                }
            }
            if (satisfied) {
                return Search.SATISFIED;
            }
            // A term becomes a trigger only if no subterm satisfies it. A subterm whose
            // candidates were all forbidden does not, so the search continues with the
            // enclosing term.
            return registerCandidate(term, enclosing, found, services);
        }

        @SuppressWarnings({ "unchecked", "rawtypes" }) // generic array creation requires the raw
        // Set array; element types are kept consistent by expandIfThenElse
        private Set<JTerm> expandIfThenElse(JTerm term, TermServices services) {
            final Set<JTerm>[] possibleSubs = new Set[term.arity()];
            boolean changed = false;
            for (int i = 0; i != term.arity(); ++i) {
                final JTerm originalSub = term.sub(i);
                possibleSubs[i] = expandIfThenElse(originalSub, services);
                changed = changed || possibleSubs[i].size() != 1
                        || possibleSubs[i].iterator().next() != originalSub;
            }

            final Set<JTerm> expansions = new LinkedHashSet<>();
            if (term.op() == IfThenElse.IF_THEN_ELSE) {
                expansions.addAll(possibleSubs[1]);
                expansions.addAll(possibleSubs[2]);
            }

            if (!changed) {
                expansions.add(term);
                return expansions;
            }

            final JTerm[] chosenSubs = new JTerm[term.arity()];
            expansions.addAll(
                combineSubterms(term, possibleSubs, chosenSubs, term.boundVars(), 0, services));
            return expansions;
        }

        private Set<JTerm> combineSubterms(JTerm originalTerm, Set<JTerm>[] possibleSubs,
                JTerm[] chosenSubs, ImmutableList<QuantifiableVariable> boundVars, int i,
                TermServices services) {
            final Set<JTerm> result = new LinkedHashSet<>();
            if (i >= possibleSubs.length) {
                final JTerm combined = services.getTermFactory().createTerm(originalTerm.op(),
                    ImmutableList.asArray(chosenSubs), boundVars);
                result.add(combined);
                return result;
            }

            for (JTerm chosen : possibleSubs[i]) {
                chosenSubs[i] = chosen;
                result.addAll(combineSubterms(originalTerm, possibleSubs, chosenSubs, boundVars,
                    i + 1, services));
            }
            return result;
        }

        /**
         * Check whether a given term (or a subterm of the term) might be a trigger candidate
         */
        private boolean mightContainTriggers(Term term) {
            if (term.freeVars().isEmpty()) {
                return false;
            }
            final Operator op = term.op();
            if (op instanceof JModality || op instanceof UpdateApplication
                    || op instanceof QuantifiableVariable) {
                return false;
            }
            return UniTrigger.passedLoopTest(term, allTerm);
        }

        /**
         * The theories' combined verdict on a trigger candidate. A single {@code FORBIDDEN}
         * discards the candidate; otherwise a single {@code PREFER_ENCLOSING} keeps the search
         * going past it.
         */
        private TriggerSupport.CandidateVerdict verdictOn(JTerm term, @Nullable JTerm enclosing,
                Services services) {
            TriggerSupport.CandidateVerdict combined = TriggerSupport.CandidateVerdict.ACCEPTABLE;
            for (final TriggerSupport support : supports) {
                switch (support.verdictOn(term, enclosing, services)) {
                    case FORBIDDEN:
                        return TriggerSupport.CandidateVerdict.FORBIDDEN;
                    case PREFER_ENCLOSING:
                        combined = TriggerSupport.CandidateVerdict.PREFER_ENCLOSING;
                        break;
                    default:
                        break;
                }
            }
            return combined;
        }

        /**
         * Offers one candidate to the theories and registers it as their verdict directs,
         * together with the derived triggers each theory provides for an accepted one.
         *
         * @param term the candidate
         * @param enclosing the term {@code term} is an argument of, null at the top of a literal
         * @param found receives the triggers registered for the literal under search
         * @param services access to the theory operators and term construction
         * @return what the registration produced for the enclosing term
         */
        private Search registerCandidate(JTerm term, @Nullable JTerm enclosing, Collected found,
                Services services) {
            final TriggerSupport.CandidateVerdict verdict = verdictOn(term, enclosing, services);
            if (verdict == TriggerSupport.CandidateVerdict.FORBIDDEN) {
                return Search.OPEN;
            }
            registerUniTrigger(term, false, false, found);
            // A theory's generalisation is a different term, not a weaker one: it can match where
            // the original does not and fail to match where the original does. Both are therefore
            // registered, so an instantiation reachable through either one stays reachable.
            List<JTerm> derived = derivedTriggersFor.get(term);
            if (derived == null) {
                derived = new ArrayList<>();
                for (final TriggerSupport support : supports) {
                    derived.addAll(support.provideTriggers(term, clauseVariables, services,
                        metavariableFactory));
                }
                derivedTriggersFor.put(term, derived);
                for (final JTerm derivedTerm : derived) {
                    registerUniTrigger(derivedTerm, true, false, found);
                }
            } else {
                // The derived triggers of an earlier occurrence are registered once; this
                // literal counts them as its own, classified against this clause's variables.
                for (final JTerm derivedTerm : derived) {
                    found.add(Objects.requireNonNull(termToTrigger.get(derivedTerm),
                        "derived triggers are registered before reuse"), isElement(derivedTerm));
                }
            }
            // A preferred-enclosing candidate is registered like any other, but leaves the
            // search open: the read around an array index determines the accessed array and
            // must become a trigger too.
            return verdict == TriggerSupport.CandidateVerdict.PREFER_ENCLOSING ? Search.OPEN
                    : Search.SATISFIED;
        }

        /** Whether a trigger term binds only some of the clause's universal variables. */
        private boolean isElement(JTerm term) {
            return !clauseVariables.subset(term.freeVars());
        }

        private void registerUniTrigger(JTerm term, boolean theoryProvided, boolean fallback,
                Collected found) {
            final boolean carriesExistential = !term.freeVars().subset(clauseVariables);
            final boolean isElement = isElement(term);
            final TriggerKind kind = theoryProvided
                    ? (carriesExistential ? TriggerKind.GENERALIZED_UNIFY : TriggerKind.GENERALIZED)
                    : (carriesExistential ? TriggerKind.NEEDS_UNIFY : TriggerKind.PATTERN);
            final ImmutableSet<QuantifiableVariable> uniVarsInTerm =
                TriggerUtils.intersect(term.freeVars(), clauseVariables);
            final UniTrigger trigger =
                createUniTrigger(term, uniVarsInTerm, kind, isElement, fallback);
            if (isElement) {
                elementsOfMultiTrigger = elementsOfMultiTrigger.add(trigger);
            } else {
                collectedTriggers.add(trigger);
            }
            found.add(trigger, isElement);
        }


        /**
         * Registers a multi-trigger for every minimal set of elements that together cover the
         * clause's universal variables.
         *
         * A covering set is minimal when each member contributes a variable the other members do
         * not, so a minimal cover never has more members than the clause has variables. The search
         * looks for such covers directly: it takes a variable that is still uncovered, tries each
         * element covering it, and abandons a branch as soon as a member is left contributing
         * nothing (see {@link #keepOwnedVariables}). Building all combinations of the elements
         * instead and keeping the covering ones yields the same instantiations, but visits 2^n
         * combinations, which is out of reach once a clause offers a few dozen elements.
         *
         * @return whether a covering multi-trigger was built
         */
        private boolean buildCoveringMultiTriggers() {
            final int before = collectedTriggers.size();
            final List<Trigger> elements = new ArrayList<>();
            final List<ImmutableSet<QuantifiableVariable>> coveredBy = new ArrayList<>();
            for (final Trigger element : elementsOfMultiTrigger) {
                elements.add(element);
                coveredBy.add(TriggerUtils
                        .intersect(((JTerm) element.getTriggerTerm()).freeVars(), clauseVariables));
            }
            coverRemainingVariables(clauseVariables, DefaultImmutableSet.nil(), new ArrayList<>(),
                elements, coveredBy);
            // every multi-trigger is new to the set, so the set grew exactly if one was built
            return collectedTriggers.size() > before;
        }

        /**
         * Extends {@code chosen} until it covers the clause variables, registering every complete
         * cover as a multi-trigger.
         *
         * @param uncovered the clause variables that no member of {@code chosen} covers yet
         * @param chosen the elements picked so far
         * @param ownedVariables for each element in {@code chosen}, the clause variables that
         *        element alone covers
         * @param elements the multi-trigger elements of the clause
         * @param coveredBy for each element, the clause variables that element covers
         */
        private void coverRemainingVariables(ImmutableSet<QuantifiableVariable> uncovered,
                ImmutableSet<Trigger> chosen,
                List<ImmutableSet<QuantifiableVariable>> ownedVariables, List<Trigger> elements,
                List<ImmutableSet<QuantifiableVariable>> coveredBy) {
            if (uncovered.isEmpty()) {
                tryAddCoveringMultiTrigger(chosen);
                return;
            }
            // Resolve one fixed variable per step: every member is then justified by the variable
            // it was picked for, so no branch grows a set that already covers the clause.
            final QuantifiableVariable target = uncovered.iterator().next();
            for (int i = 0, sz = elements.size(); i < sz; i++) {
                final Trigger element = elements.get(i);
                final ImmutableSet<QuantifiableVariable> covers = coveredBy.get(i);
                if (!covers.contains(target) || chosen.contains(element)) {
                    continue;
                }
                final List<ImmutableSet<QuantifiableVariable>> owned =
                    new ArrayList<>(ownedVariables.size() + 1);
                if (!keepOwnedVariables(ownedVariables, covers, owned)) {
                    continue;
                }
                ImmutableSet<QuantifiableVariable> remaining = uncovered;
                for (final QuantifiableVariable covered : covers) {
                    remaining = remaining.remove(covered);
                }
                owned.add(TriggerUtils.intersect(covers, uncovered));
                coverRemainingVariables(remaining, chosen.add(element), owned, elements, coveredBy);
            }
        }

        /**
         * Takes the variables a newly picked element covers away from the elements picked before
         * it. An element that is left owning nothing covers only variables the others already
         * cover, so the cover under construction would still cover the clause without it. Such a
         * cover is never built: a multi-trigger fires only when all of its elements match, so the
         * cover without the element fires whenever the one with it does, and yields the same
         * instantiations from fewer matches.
         *
         * @param ownedVariables for each element picked so far, the variables it alone covers
         * @param covers the clause variables the newly picked element covers
         * @param owned receives the reduced ownership of the elements picked so far
         * @return whether every element picked so far still owns a variable
         */
        private boolean keepOwnedVariables(List<ImmutableSet<QuantifiableVariable>> ownedVariables,
                ImmutableSet<QuantifiableVariable> covers,
                List<ImmutableSet<QuantifiableVariable>> owned) {
            for (final ImmutableSet<QuantifiableVariable> ownedByEarlier : ownedVariables) {
                ImmutableSet<QuantifiableVariable> left = ownedByEarlier;
                for (final QuantifiableVariable covered : covers) {
                    left = left.remove(covered);
                }
                if (left.isEmpty()) {
                    return false;
                }
                owned.add(left);
            }
            return true;
        }

        /**
         * If the given combination of elements together covers all universal variables of the
         * clause, build a multi-trigger from it, add it to the trigger set and return {@code true};
         * otherwise return {@code false}.
         *
         * @param combination a set of uni-trigger elements
         */
        private boolean tryAddCoveringMultiTrigger(ImmutableSet<Trigger> combination) {
            ImmutableSet<QuantifiableVariable> coveredVariables = DefaultImmutableSet.nil();
            for (Trigger element : combination) {
                coveredVariables =
                    coveredVariables.union(((JTerm) element.getTriggerTerm()).freeVars());
            }
            if (clauseVariables.subset(coveredVariables)) {
                Trigger multiTrigger = createMultiTrigger(combination, clause, clauseVariables);
                collectedTriggers.add(multiTrigger);
                return true;
            }
            return false;
        }
    }

    public JTerm getQuantifiedFormula() {
        return allTerm;
    }

    public ImmutableSet<Trigger> getAllTriggers() {
        return allTriggers;
    }

    public Substitution getReplacementWithMVs() {
        return replacementWithMVs;
    }

    public ImmutableSet<QuantifiableVariable> getUniQuantifiedVariables() {
        return uniQuantifiedVariables;
    }
}
