/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.OpCollector;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.FindTaclet;
import de.uka.ilkd.key.rule.NoPosTacletApp;

import org.key_project.logic.Name;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.termProjection.TermBuffer;
import org.key_project.prover.strategy.costbased.termfeature.EqTermFeature;
import org.key_project.prover.strategy.costbased.termfeature.SubTermFeature;
import org.key_project.prover.strategy.costbased.termfeature.TermFeature;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static org.key_project.prover.strategy.StaticFeatureCollection.add;
import static org.key_project.prover.strategy.StaticFeatureCollection.any;
import static org.key_project.prover.strategy.StaticFeatureCollection.op;

/**
 * The axioms of an observer as the strategy uses them: term features for the select terms of
 * the axioms, and the taclets that limit the observer.
 *
 * <p>
 * The axioms are the taclets of the rule sets {@code classAxiom} and {@code partialInvAxiom}
 * whose find term is the observer. A select term of an axiom is a select term in the
 * replacewith or add part of the taclet. Its instance for an observer term is the select term
 * with the schema variables of the find term instantiated by the subterms of the observer term.
 * </p>
 *
 * <p>
 * An axiom can contain limited counterparts of the observer in place of its non-defining
 * occurrences, and it can select fields of the self terms of these limited observers. When the
 * axiom is applied, such a select term enters the sequent together with the limited observer.
 * A select term on the self term of an axiom is therefore left out, if an axiom selects the
 * same field of the self term of a limited observer.
 * </p>
 *
 * <p>
 * Objects of this class are thread-safe. An object depends only on the taclets of the proof,
 * not on the goal it was created for.
 * </p>
 */
public final class ObserverDefinition {
    private static final RuleSet CLASS_AXIOM = new RuleSet(new Name("classAxiom"));
    private static final RuleSet PARTIAL_INV_AXIOM = new RuleSet(new Name("partialInvAxiom"));
    private static final RuleSet LIMIT_OBSERVER = new RuleSet(new Name("limitObserver"));

    private static final TermFeature ANY = any();

    /**
     * A select term of an axiom and the find term of the axiom. The schema variables of the
     * select term are subterms of the find term.
     */
    private record SelectTerm(JTerm term, JTerm find) {
        /** Returns true if the two select terms have the same instances. */
        boolean hasSameInstances(SelectTerm other) {
            return equalsModFindSVs(term, find, other.term, other.find);
        }
    }

    /**
     * The instantiations of the schema variables of the find terms. The i-th buffer holds the
     * i-th subterm of the observer term.
     */
    private final TermBuffer[] instantiations;
    private final List<SelectTerm> selectTerms;
    private final List<Name> limitTaclets;
    private final boolean containsLimitedObserver;
    /**
     * The results of {@link #selectTermFeatures} by the sorts of the subterms of the observer
     * term. The axioms whose find term matches an observer term depend only on these sorts.
     * The map gets one entry for each list of sorts of an observer term of the proof.
     */
    private final Map<ImmutableList<Sort>, List<TermFeature>> selectTermFeaturesBySorts =
        new ConcurrentHashMap<>();

    private ObserverDefinition(TermBuffer[] instantiations, List<SelectTerm> selectTerms,
            List<Name> limitTaclets, boolean containsLimitedObserver) {
        this.instantiations = instantiations;
        this.selectTerms = List.copyOf(selectTerms);
        this.limitTaclets = List.copyOf(limitTaclets);
        this.containsLimitedObserver = containsLimitedObserver;
    }

    /**
     * Creates the definition of an observer from the taclets of a goal. The taclets of the rule
     * sets {@code classAxiom}, {@code partialInvAxiom} and {@code limitObserver} are the same
     * for all goals of a proof, so the result does not depend on the goal.
     *
     * @param unlimited the observer
     * @param limited the limited counterpart of the observer
     * @param goal a goal of the proof
     * @return the definition of the observer
     */
    public static ObserverDefinition create(IObserverFunction unlimited,
            IObserverFunction limited, Goal goal) {
        final Services services = goal.proof().getServices();
        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();

        final List<FindTaclet> axiomTaclets = new ArrayList<>();
        final List<Name> limitTaclets = new ArrayList<>();
        for (NoPosTacletApp app : goal.ruleAppIndex().tacletIndex().allNoPosTacletAppsStream()
                .toList()) {
            if (!(app.taclet() instanceof FindTaclet taclet) || taclet.find().op() != unlimited) {
                continue;
            }
            final ImmutableList<RuleSet> ruleSets = taclet.getRuleSets();
            if (ruleSets.contains(LIMIT_OBSERVER)) {
                limitTaclets.add(taclet.name());
            } else if ((ruleSets.contains(CLASS_AXIOM) || ruleSets.contains(PARTIAL_INV_AXIOM))
                    && hasDistinctSVsAsSubs(taclet.find())) {
                axiomTaclets.add(taclet);
            }
        }

        final int selfPos = unlimited.isStatic() ? -1
                : unlimited.getHeapCount(services) * unlimited.getStateCount();
        final Set<Operator> fieldsOfLimitedSelf = new HashSet<>();
        final OpCollector operators = new OpCollector();
        for (FindTaclet taclet : axiomTaclets) {
            for (JTerm term : replacewithAndAddTerms(taclet)) {
                term.execPostOrder(operators);
                collectFieldsOfLimitedSelf(term, term, limited, selfPos, heapLDT,
                    fieldsOfLimitedSelf);
            }
        }

        final List<SelectTerm> selectTerms = new ArrayList<>();
        for (FindTaclet taclet : axiomTaclets) {
            final JTerm find = taclet.find();
            final @Nullable Operator selfSV = selfPos < 0 ? null : find.sub(selfPos).op();
            for (JTerm term : replacewithAndAddTerms(taclet)) {
                collectSelectTerms(term, find, selfSV, fieldsOfLimitedSelf, heapLDT, selectTerms);
            }
        }

        final TermBuffer[] instantiations = new TermBuffer[unlimited.arity()];
        Arrays.setAll(instantiations, i -> new TermBuffer());
        final SpecificationRepository specRepos = services.getSpecificationRepository();
        final boolean containsLimitedObserver = operators.ops().stream()
                .anyMatch(operator -> operator instanceof IObserverFunction observer
                        && specRepos.unlimitObs(observer) != observer);
        return new ObserverDefinition(instantiations, selectTerms, limitTaclets,
            containsLimitedObserver);
    }

    /**
     * Returns true if an axiom of the observer contains a limited observer.
     *
     * @return true if an axiom contains a limited observer
     */
    public boolean containsLimitedObserver() {
        return containsLimitedObserver;
    }

    /**
     * Returns the names of the taclets that limit the observer.
     *
     * @return the names of the taclets
     */
    public List<Name> limitTaclets() {
        return limitTaclets;
    }

    /**
     * Returns term features that accept the instances of the select terms of the axioms for the
     * given observer term, one feature per select term. Only the axioms whose find term matches
     * the observer term contribute. The features compare with the subterms of the observer
     * term; this method assigns them to term buffers of the given state.
     *
     * @param observerTerm a term that is the observer or its limited counterpart
     * @param mState the state in which the returned features are evaluated
     * @return the term features
     */
    public List<TermFeature> selectTermFeatures(JTerm observerTerm, MutableState mState) {
        assert observerTerm.arity() == instantiations.length;
        for (int i = 0; i < instantiations.length; i++) {
            instantiations[i].setContent(observerTerm.sub(i), mState);
        }
        return selectTermFeaturesBySorts.computeIfAbsent(observerTerm.subs().map(JTerm::sort),
            this::createSelectTermFeatures);
    }

    /**
     * Creates the term features for the observer terms whose subterms have the given sorts.
     * Select terms with the same instances get one feature.
     */
    private List<TermFeature> createSelectTermFeatures(ImmutableList<Sort> sorts) {
        final List<SelectTerm> matching = new ArrayList<>();
        final List<TermFeature> result = new ArrayList<>();
        for (SelectTerm selectTerm : selectTerms) {
            if (matches(selectTerm.find(), sorts)
                    && matching.stream().noneMatch(selectTerm::hasSameInstances)) {
                matching.add(selectTerm);
                result.add(createInstanceFeature(selectTerm.term(), selectTerm.find(),
                    instantiations));
            }
        }
        return List.copyOf(result);
    }

    /**
     * Returns true if the find term matches the observer terms whose subterms have the given
     * sorts.
     */
    private static boolean matches(JTerm find, ImmutableList<Sort> sorts) {
        for (int i = 0; i < find.arity(); i++) {
            if (!sorts.get(i).extendsTrans(find.sub(i).sort())) {
                return false;
            }
        }
        return true;
    }

    /**
     * Returns true if the two schematic terms are equal, where a schema variable of the first
     * find term equals the schema variable at the same position of the second find term. Such
     * terms have the same instances.
     */
    private static boolean equalsModFindSVs(JTerm term1, JTerm find1, JTerm term2, JTerm find2) {
        if (term1.op() instanceof SchemaVariable) {
            return term2.op() instanceof SchemaVariable
                    && indexOfSub(find1, term1.op()) == indexOfSub(find2, term2.op());
        }
        if (term1.op() != term2.op()) {
            return false;
        }
        for (int i = 0; i < term1.arity(); i++) {
            if (!equalsModFindSVs(term1.sub(i), find1, term2.sub(i), find2)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Returns a term feature that accepts the instance of a schematic term. A schema variable
     * of the find term stands for the content of its buffer. The operator and the constants
     * among the subterms are tested first. These tests do not read the buffers.
     */
    private static TermFeature createInstanceFeature(JTerm schematic, JTerm find,
            TermBuffer[] instantiations) {
        if (schematic.op() instanceof SchemaVariable) {
            return EqTermFeature.create(instantiations[indexOfSub(find, schematic.op())],
                RENAMING_TERM_PROPERTY);
        }
        final int arity = schematic.arity();
        if (arity == 0) {
            return op(schematic.op());
        }
        final TermFeature[] constants = new TermFeature[arity];
        final TermFeature[] others = new TermFeature[arity];
        Arrays.fill(constants, ANY);
        Arrays.fill(others, ANY);
        for (int i = 0; i < arity; i++) {
            final JTerm sub = schematic.sub(i);
            final TermFeature feature = createInstanceFeature(sub, find, instantiations);
            if (sub.arity() == 0 && !(sub.op() instanceof SchemaVariable)) {
                constants[i] = feature;
            } else {
                others[i] = feature;
            }
        }
        return add(op(schematic.op()), SubTermFeature.create(constants),
            SubTermFeature.create(others));
    }

    /**
     * Collects the select terms of a term whose schema variables all occur in the find term. A
     * select term on the self term through one of the given fields is left out.
     */
    private static void collectSelectTerms(JTerm term, JTerm find, @Nullable Operator selfSV,
            Set<Operator> fieldsOfLimitedSelf, HeapLDT heapLDT, List<SelectTerm> result) {
        if (heapLDT.isSelectOp(term.op())) {
            final JTerm object = term.sub(1);
            final JTerm field = term.sub(2);
            final boolean selectOfLimitedSelf =
                object.op() == selfSV && fieldsOfLimitedSelf.contains(field.op());
            if (!selectOfLimitedSelf && hasOnlySVsOfFind(term, find)) {
                result.add(new SelectTerm(term, find));
            }
        }
        for (JTerm sub : term.subs()) {
            collectSelectTerms(sub, find, selfSV, fieldsOfLimitedSelf, heapLDT, result);
        }
    }

    /**
     * Collects the fields that an axiom selects of the self terms of its limited observers.
     *
     * @param term the subterm of the axiom that is searched for limited observers
     * @param axiom a replacewith or add term of the axiom
     */
    private static void collectFieldsOfLimitedSelf(JTerm term, JTerm axiom,
            IObserverFunction limited, int selfPos, HeapLDT heapLDT, Set<Operator> result) {
        if (term.op() == limited && selfPos >= 0) {
            collectSelectedFields(axiom, term.sub(selfPos), heapLDT, result);
        }
        for (JTerm sub : term.subs()) {
            collectFieldsOfLimitedSelf(sub, axiom, limited, selfPos, heapLDT, result);
        }
    }

    /** Collects the fields that the term selects of the object. */
    private static void collectSelectedFields(JTerm term, JTerm object, HeapLDT heapLDT,
            Set<Operator> result) {
        if (heapLDT.isSelectOp(term.op())
                && RENAMING_TERM_PROPERTY.equalsModThisProperty(term.sub(1), object)) {
            result.add(term.sub(2).op());
        }
        for (JTerm sub : term.subs()) {
            collectSelectedFields(sub, object, heapLDT, result);
        }
    }

    /** Returns the formulas and terms of the replacewith and add parts of a taclet. */
    private static List<JTerm> replacewithAndAddTerms(FindTaclet taclet) {
        final List<JTerm> result = new ArrayList<>();
        for (TacletGoalTemplate template : taclet.goalTemplates()) {
            addFormulas(template.sequent(), result);
            final Object replacewith = template.replaceWithExpressionAsObject();
            if (replacewith instanceof JTerm term) {
                result.add(term);
            } else if (replacewith instanceof Sequent sequent) {
                addFormulas(sequent, result);
            }
        }
        return result;
    }

    private static void addFormulas(Sequent sequent, List<JTerm> result) {
        for (SequentFormula formula : sequent) {
            result.add((JTerm) formula.formula());
        }
    }

    /** Returns true if the subterms of the find term are distinct schema variables. */
    private static boolean hasDistinctSVsAsSubs(JTerm find) {
        for (int i = 0; i < find.arity(); i++) {
            if (!(find.sub(i).op() instanceof SchemaVariable)
                    || indexOfSub(find, find.sub(i).op()) != i) {
                return false;
            }
        }
        return true;
    }

    /** Returns true if every schema variable of the term is a subterm of the find term. */
    private static boolean hasOnlySVsOfFind(JTerm term, JTerm find) {
        final OpCollector collector = new OpCollector();
        term.execPostOrder(collector);
        for (Operator op : collector.ops()) {
            if (op instanceof SchemaVariable && indexOfSub(find, op) < 0) {
                return false;
            }
        }
        return true;
    }

    /** Returns the position of the subterm of the find term with the operator, or -1. */
    private static int indexOfSub(JTerm find, Operator op) {
        for (int i = 0; i < find.arity(); i++) {
            if (find.sub(i).op() == op) {
                return i;
            }
        }
        return -1;
    }
}
