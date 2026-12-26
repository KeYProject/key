/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.EnumSet;
import java.util.List;
import java.util.Objects;
import java.util.SequencedSet;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermServices;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.logic.op.Quantifier;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TheoryReasoning.LiteralDecision;
import de.uka.ilkd.key.strategy.quantifierHeuristics.theory.TriggerSupport;
import de.uka.ilkd.key.strategy.quantifierHeuristics.tiebreak.QuantifierInstantiationTieBreak;
import de.uka.ilkd.key.strategy.quantifierHeuristics.tiebreak.QuantifierInstantiationTieBreak.Scorer;

import org.key_project.logic.Term;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.NumberRuleAppCost;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.quantifierHeuristics.Origin;
import org.key_project.prover.strategy.costbased.quantifierHeuristics.TriggerTreatment;
import org.key_project.util.collection.DefaultImmutableMap;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableMap;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


@NullMarked
class Instantiation {


    /** universally quantifiable variable bound in<code>allTerm</code> */
    private final QuantifiableVariable firstVar;

    private final Term matrix;

    /** The literals of the sequent, prepared for the cost prediction of every instance. */
    private final PredictCostProver.PreparedAxioms axioms;

    /** The candidate instances found on the sequent, with their costs and origins. */
    private final InstanceTable instances = new InstanceTable();

    /**
     * The literals that hold in the sequent, prepared for the first match that needs them. Only
     * kept while the instances are computed.
     */
    private @Nullable Facts facts;

    /** The tie-break scorer, prepared lazily on the first tie-break request and reused. */
    private @Nullable Scorer scorer;

    /** The strategy the {@link #scorer} was prepared with; a change re-prepares it. */
    private @Nullable QuantifierInstantiationTieBreak scorerStrategy;

    /** the <code>TriggersSet</code> of this <code>allTerm</code> */
    private final TriggersSet triggersSet;

    /** The sequent, kept for the tie-break view. */
    private final Sequent sequent;

    /** How much this instantiation is told about the theories. */
    private final TriggerTreatment treatment;

    // the constructor only fills its own instance tables via helpers, which the EISOP
    // initialization check cannot model
    @SuppressWarnings({ "initialization.method.invocation.invalid",
        "method.invocation.invalid" })
    private Instantiation(Term allterm, Sequent seq,
            PredictCostProver.PreparedAxioms axioms, Services services,
            TriggerTreatment treatment) {
        this.sequent = seq;
        this.axioms = axioms;
        firstVar = allterm.varsBoundHere(0).get(0);
        matrix = TriggerUtils.discardQuantifiers(allterm);
        /* Terms bound in every formula on <code>goal</code> */
        this.treatment = treatment;
        triggersSet = TriggersSet.create((JTerm) allterm, services, treatment.isClassic());
        addInstances(sequentToTerms(seq), services);
        if (treatment.admits(Origin.THEORY_DIRECT)) {
            addTheoryInstances((JTerm) matrix,
                services.getProfile().getTheorySupports(treatment.isClassic()), services);
        }
        facts = null;
    }

    /**
     * Adds the instance candidates the theories supply for {@code term} and descends into its
     * subterms.
     *
     * Matching binds the quantified variable to a subterm of the term it matched, so it never
     * produces an instance that stands in no trigger position. A theory supplies such an instance
     * directly. Which subterms yield one depends on the theory, the descent over the matrix does
     * not, so every support is called on every subterm. A supplied candidate is costed like a
     * matched one.
     *
     * The caller asks the treatment for {@link Origin#THEORY_DIRECT} before the walk starts,
     * so a treatment that admits no direct instances does not pay for the descent.
     *
     * @param term a subterm of the matrix
     * @param supports the theories to consult
     * @param services access to the theories
     */
    private void addTheoryInstances(JTerm term, List<? extends TriggerSupport> supports,
            Services services) {
        for (final TriggerSupport support : supports) {
            for (final JTerm inst : support.provideInstances(term, firstVar, services)) {
                final ImmutableMap<QuantifiableVariable, Term> varMap =
                    DefaultImmutableMap.<QuantifiableVariable, Term>nilMap().put(firstVar, inst);
                record(null, new Substitution(varMap), Origin.THEORY_DIRECT, false, services);
            }
        }
        for (int i = 0; i < term.arity(); i++) {
            addTheoryInstances(term.sub(i), supports, services);
        }
    }

    private record Cached(Term qf, Sequent seq, TriggerTreatment treatment,
            Instantiation result) {
    }

    /**
     * Per-thread single-entry cache for {@link #create}. The parallel prover computes quantifier
     * cost concurrently, so a shared cache would hand the same {@link Instantiation}, with its
     * mutable instance table, to several workers at once. Confining it to one worker
     * also drops the cross-proof lock the class used to take. The prepared axioms of the entry
     * are used again for every other formula of the same sequent.
     */
    // EISOP rejects the type argument although ThreadLocal's parameter is nullable-bounded
    @SuppressWarnings("type.argument.type.incompatible")
    private static final ThreadLocal<Cached> lastCreate = new ThreadLocal<Cached>();

    static Instantiation create(Term qf, Sequent seq, Services services,
            TriggerTreatment treatment) {
        final Cached cached = lastCreate.get();
        if (cached != null && qf == cached.qf() && seq == cached.seq()
                && treatment == cached.treatment()) {
            return cached.result();
        }
        final PredictCostProver.PreparedAxioms axioms = cached != null && seq == cached.seq()
                ? cached.result().axioms
                : PredictCostProver.prepare(collectAssumedLiterals(seq, services), services);
        final Instantiation result = new Instantiation(qf, seq, axioms, services, treatment);
        lastCreate.set(new Cached(qf, seq, treatment, result));
        return result;
    }

    private static ImmutableSet<Term> sequentToTerms(Sequent seq) {
        ImmutableList<Term> res = ImmutableList.nil();
        for (final SequentFormula cf : seq) {
            res = res.prepend(cf.formula());
        }
        return DefaultImmutableSet.fromImmutableList(res);
    }

    /**
     * For each trigger, match it against the sequent terms and store every resulting instantiation
     * together with its predicted cost in the instance table.
     *
     * @param terms the sequent terms the triggers are matched against
     */
    private void addInstances(ImmutableSet<Term> terms, Services services) {
        boolean matchedByOwnTerms = false;
        for (final Trigger t : triggersSet.getAllTriggers()) {
            if (t.isTheoryProvided()) {
                continue;
            }
            for (final Substitution sub : t.getSubstitutionsFromTerms(terms, services)) {
                record(t, sub,
                    sub.isSolvedByTheory() ? Origin.SOLVED_POSITION : Origin.OWN_PATTERN,
                    false, services);
                matchedByOwnTerms |= !sub.hasInstantiatedMetavariables();
            }
        }
        for (final Trigger t : triggersSet.getAllTriggers()) {
            if (!t.isTheoryProvided()) {
                continue;
            }
            final boolean fallback = t.isFallback();
            final ImmutableSet<Substitution> unified =
                t.getSubstitutionsFromTerms(terms, services, false);
            for (final Substitution sub : unified) {
                record(t, sub, fallback ? Origin.FALLBACK : Origin.THEORY_UNIFIED,
                    matchedByOwnTerms, services);
            }
            // The treatment is asked before the matching runs, not in record: computing matches
            // no treatment admits would be wasted work.
            if (treatment.admits(Origin.THEORY_MATCHED)) {
                for (final Substitution sub : t.getSubstitutionsFromTerms(terms, services, true)) {
                    if (!unified.contains(sub)) {
                        record(t, sub, fallback ? Origin.FALLBACK : Origin.THEORY_MATCHED,
                            matchedByOwnTerms, services);
                    }
                }
            }
        }
    }

    /**
     * Records one instance candidate: drops it if the treatment does not admit its origin or
     * its cost cannot be predicted, otherwise costs it with the surcharge of its origin and its
     * substitution on top of its prediction. Only the cheapest offer for an instance is kept.
     *
     * The prediction neither computes sums nor chooses the branches of if-then-else terms. For a
     * match with a solved sum, {@link Facts} therefore checks again whether the instances of the
     * literals with the trigger hold. The instance is dropped if a literal holds and the formula is
     * a single clause with one variable,
     * because it then says nothing new. With a second variable another instance of it can still be
     * useful. If a literal is refuted, the instance has no surcharge for its origin; a
     * substitution with instantiated metavariables keeps its surcharge.
     *
     * @param trigger the trigger that matched, null if a theory supplied the instance
     * @param sub the instantiation found
     * @param origin why the instance is offered
     * @param matchedByOwnTerms whether some term of the formula matched the sequent without
     *        instantiated metavariables
     * @param services access to the theories
     */
    private void record(@Nullable Trigger trigger, Substitution sub, Origin origin,
            boolean matchedByOwnTerms, Services services) {
        if (!treatment.admits(origin)) {
            return;
        }
        final long cost = PredictCostProver.computerInstanceCost(sub, (JTerm) getMatrix(),
            axioms, services);
        if (cost == -1) {
            return;
        }
        boolean refuted = false;
        if (sub.isSolvedByTheory() && trigger instanceof UniTrigger uniTrigger) {
            final Set<LiteralDecision> decisions = decideLiterals(uniTrigger, sub, services);
            if (decisions.contains(LiteralDecision.PROVED) && matrix.op() != Junctor.AND
                    && uniTrigger.getUniVariables().size() == 1) {
                return;
            }
            refuted = decisions.contains(LiteralDecision.REFUTED);
        }
        final long surcharge =
            getSurcharge(sub, refuted ? Origin.OWN_PATTERN : origin, matchedByOwnTerms);
        instances.record(Objects.requireNonNull(sub.getSubstitutedTerm(firstVar)),
            cost + surcharge, origin);
    }

    /**
     * Returns for the instances of the literals with the trigger whether they hold, are false, or
     * neither, see {@link Facts#decideLiteral}.
     */
    private Set<LiteralDecision> decideLiterals(UniTrigger trigger, Substitution match,
            Services services) {
        Facts facts = this.facts;
        if (facts == null) {
            facts = new Facts(collectAssumedLiterals(sequent, services), services);
            this.facts = facts;
        }
        final Set<LiteralDecision> decisions = EnumSet.noneOf(LiteralDecision.class);
        for (final JTerm literal : trigger.getLiterals()) {
            if (match.isTotalOn(literal.freeVars())) {
                decisions.add(
                    facts.decideLiteral((JTerm) match.applyWithoutCasts(literal, services)));
            }
        }
        return decisions;
    }

    /**
     * Returns what an instance costs on top of its predicted cost, by its substitution and its
     * origin.
     *
     * A predicted cost is a product of clause sizes (see {@link PredictCostProver}), so any
     * surcharge above that range puts the instance behind every unsurcharged one; the exact
     * values do not matter.
     *
     * A solved position costs extra: the instance is a term the matched term does not contain,
     * so it is offered behind those the two terms produced by agreeing throughout. A
     * theory trigger's structural match costs extra only when some term of the formula matched
     * the sequent: such a match binds the trigger's metavariable to a term the trigger never
     * read, so where the formula's own terms match, their instances come first, and where they
     * do not, it is all there is and costs what it predicts. A fallback instance follows the
     * same rule: its clause had no trigger, but another clause of the formula may have matched.
     *
     * An instance of a substitution with instantiated metavariables costs extra as well, because
     * the matched term does not contain it, see
     * {@link Substitution#hasInstantiatedMetavariables()}. Such a substitution does not count as
     * a match of the formula's own terms.
     *
     * @param sub the substitution that contains the instance
     * @param origin why the instance is offered
     * @param matchedByOwnTerms whether some term of the formula matched the sequent without
     *        instantiated metavariables
     * @return the surcharge
     */
    private static long getSurcharge(Substitution sub, Origin origin, boolean matchedByOwnTerms) {
        return (sub.hasInstantiatedMetavariables() ? NEW_TERM_SURCHARGE : 0) + switch (origin) {
            case SOLVED_POSITION -> NEW_TERM_SURCHARGE;
            case THEORY_MATCHED, FALLBACK -> matchedByOwnTerms ? THEORY_TRIGGER_SURCHARGE : 0;
            default -> 0;
        };
    }

    /** Surcharge of {@link Origin#THEORY_MATCHED} instances, see {@link #getSurcharge}. */
    private static final long THEORY_TRIGGER_SURCHARGE = 10000L;

    /**
     * Surcharge of {@link Origin#SOLVED_POSITION} instances and of substitutions with
     * instantiated metavariables, see {@link #getSurcharge}.
     */
    private static final long NEW_TERM_SURCHARGE = 10000L;

    /**
     * Collects the formulas of the antecedent and the negated formulas of the succedent, without
     * the quantified ones.
     */
    private static ImmutableSet<JTerm> collectAssumedLiterals(Sequent seq,
            TermServices services) {
        ImmutableList<JTerm> assertLits = ImmutableList.nil();
        for (final SequentFormula cf : seq.antecedent()) {
            final Term atom = cf.formula();
            final var op = atom.op();
            if (!(op == Quantifier.ALL || op == Quantifier.EX)) {
                assertLits = assertLits.prepend((JTerm) atom);
            }
        }
        for (final SequentFormula cf : seq.succedent()) {
            final Term atom = cf.formula();
            final var op = atom.op();
            if (!(op == Quantifier.ALL || op == Quantifier.EX)) {
                assertLits = assertLits
                        .prepend(services.getTermBuilder().not((JTerm) atom));
            }
        }
        return DefaultImmutableSet.fromImmutableList(assertLits);
    }

    /**
     * Try to find the cost of an instance(inst) according its quantified formula and current goal.
     */
    static RuleAppCost computeCost(Term inst, Term form, Sequent seq, Services services,
            TriggerTreatment treatment) {
        return create(form, seq, services, treatment).computeCostHelp(inst, services);
    }

    private RuleAppCost computeCostHelp(Term inst, Services services) {
        final InstanceTable.Entry entry = instances.entryOf(inst, services);
        if (entry == null) {
            return TopRuleAppCost.INSTANCE;
        }
        return NumberRuleAppCost.create(entry.cost());
    }

    /**
     * The within-band tie-break cost of an instance, from the given tie-break strategy. Creates (or
     * reuses) the instantiation for the quantified formula, prepares the strategy's per-formula
     * facts once, and scores the instance.
     *
     * @param inst the candidate instance
     * @param form the quantified formula
     * @param seq the sequent
     * @param goal the goal, for the branch history the generation signal needs
     * @param services access to the theory operators
     * @param treatment how much the heuristic is told about the theories
     * @param strategy the tie-break strategy
     * @return the tie-break cost
     */
    static RuleAppCost computeTieBreak(Term inst, Term form, Sequent seq,
            Goal goal, Services services, TriggerTreatment treatment,
            QuantifierInstantiationTieBreak strategy) {
        return create(form, seq, services, treatment).tieBreak(inst, goal, services, strategy);
    }

    /**
     * The tie-break cost of an instance, delegating to {@code strategy}. The strategy's per-formula
     * facts are prepared once on the first request and reused; a change of strategy re-prepares
     * them.
     */
    private RuleAppCost tieBreak(Term inst, Goal goal, Services services,
            QuantifierInstantiationTieBreak strategy) {
        if (scorer == null || scorerStrategy != strategy) {
            scorer = strategy.prepare(new QuantifierInstantiationTieBreak.View(
                instances.instances(), sequent, goal, services));
            scorerStrategy = strategy;
        }
        return NumberRuleAppCost.create(scorer.tieBreak(instances.normalize(inst, services)));
    }

    /** The instances found, the one offered last comes first. */
    SequencedSet<Term> getSubstitution() {
        return instances.instances().reversed();
    }

    private Term getMatrix() {
        return matrix;
    }

}
