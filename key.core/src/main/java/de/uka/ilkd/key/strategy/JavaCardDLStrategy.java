/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.util.concurrent.atomic.AtomicLong;
import java.util.function.Predicate;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.QueryExpand;
import de.uka.ilkd.key.rule.UseDependencyContractRule;
import de.uka.ilkd.key.strategy.feature.*;
import de.uka.ilkd.key.strategy.feature.findprefix.FindPrefixRestrictionFeature;
import de.uka.ilkd.key.strategy.feature.findprefix.FindPrefixRestrictionFeature.PositionModifier;
import de.uka.ilkd.key.strategy.feature.findprefix.FindPrefixRestrictionFeature.PrefixChecker;
import de.uka.ilkd.key.strategy.termProjection.*;
import de.uka.ilkd.key.strategy.termfeature.*;
import de.uka.ilkd.key.strategy.termgenerator.HeapGenerator;
import de.uka.ilkd.key.util.PerfScope;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.proof.rulefilter.SetRuleFilter;
import org.key_project.prover.rules.IBuiltInRule;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.ComponentStrategy;
import org.key_project.prover.strategy.costbased.CostBand;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.feature.*;
import org.key_project.prover.strategy.costbased.feature.instantiator.ChoicePoint;
import org.key_project.prover.strategy.costbased.termProjection.FocusFormulaProjection;
import org.key_project.prover.strategy.costbased.termProjection.FocusProjection;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;
import org.key_project.prover.strategy.costbased.termProjection.TermBuffer;
import org.key_project.prover.strategy.costbased.termfeature.TermFeature;
import org.key_project.prover.strategy.costbased.termfeature.TermPredicateTermFeature;
import org.key_project.prover.strategy.costbased.termgenerator.SequentFormulasGenerator;

import org.jspecify.annotations.NonNull;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static de.uka.ilkd.key.strategy.JavaStaticFeatureCollection.*;

/// This strategy is the catch-all for Java related features that are either
/// cross-cutting or one of the features that do not fit well into any other
/// strategy.
///
/// Do not create directly, instead use [JavaCardDLStrategyFactory].
@SuppressWarnings("auxiliaryclass") // cost constants are read from the auxiliary holder classes
// HeapSelectCost / JavaCardDLCost in JavaCardDLCosts.java, see the qualified references
// below (the javac lint cannot be suppressed on the import statements themselves)
public class JavaCardDLStrategy extends JavaAbstractFeatureStrategy
        implements ComponentStrategy<Goal> {
    public static final AtomicLong PERF_COMPUTE = new AtomicLong();
    public static final AtomicLong PERF_APPROVE = new AtomicLong();
    public static final AtomicLong PERF_INSTANTIATE = new AtomicLong();

    public static final String JAVA_CARD_DL_STRATEGY = "JavaCardDLStrategy";

    /**
     * Zero cost if the find term is a limited observer term with succedent polarity, the
     * observer is not recursive, and no taclet has limited the unlimited term on the branch.
     * The definition of such a term is unfolded in finitely many steps.
     */
    private static final Feature NON_RECURSIVE_OBSERVER_WITH_SUCCEDENT_POLARITY =
        add(SuccedentPolarityFeature.INSTANCE, not(RecursiveObserverFeature.INSTANCE),
            not(ObserverLimitedByTacletFeature.INSTANCE));

    /**
     * Zero cost if the smallest formula that contains the find term is a formula of the
     * antecedent.
     */
    private static final Feature SMALLEST_FORMULA_IN_ANTECEDENT =
        new FindPrefixRestrictionFeature(PositionModifier.SMALLEST_FORMULA,
            PrefixChecker.TOP_LEVEL, PrefixChecker.ANTEC);

    protected final StrategyProperties strategyProperties;

    private final Feature costComputationF;
    private final Feature approvalF;
    private final Feature instantiationF;

    private final HeapLDT heapLDT;

    private final JavaArithTermFeatures tf;
    private final FormulaTermFeatures ff;


    protected JavaCardDLStrategy(Proof proof, StrategyProperties strategyProperties) {
        super(proof);
        heapLDT = getServices().getTypeConverter().getHeapLDT();

        this.strategyProperties = strategyProperties.clone();

        this.tf = new JavaArithTermFeatures(getServices().getTypeConverter().getIntegerLDT());
        this.ff = new FormulaTermFeatures(this.tf);

        setupCostComputationF(costComputationDispatcher);
        setupApprovalDispatcher(approvalDispatcher);
        setupInstantiationF(instantiationDispatcher);

        costComputationF = setupGlobalF(costComputationDispatcher);
        instantiationF = setupGlobalF(instantiationDispatcher);
        approvalF = add(setupApprovalF(), approvalDispatcher);
    }


    protected final RuleSetDispatchFeature getCostComputationDispatcher() {
        return costComputationDispatcher;
    }

    protected Feature setupGlobalF(@NonNull Feature dispatcher) {
        final String queryProp =
            strategyProperties.getProperty(StrategyProperties.QUERY_OPTIONS_KEY);
        final Feature queryF;
        switch (queryProp) {
            case StrategyProperties.QUERY_ON -> queryF =
                querySpecFeature(add(queryContractF(), new QueryExpandCost(200, 1, 1, false)));
            case StrategyProperties.QUERY_RESTRICTED ->
                // All tests in the example directory pass with this strategy.
                // Hence, the old query_on strategy is obsolete.
                queryF =
                    querySpecFeature(add(queryContractF(), new QueryExpandCost(500, 0, 1, true)));
            case StrategyProperties.QUERY_OFF -> queryF = querySpecFeature(inftyConst());
            default -> {
                queryF = null;
                assert false;
            }
        }

        final Feature depSpecF;
        final String depProp = strategyProperties.getProperty(StrategyProperties.DEP_OPTIONS_KEY);
        final SetRuleFilter depFilter = new SetRuleFilter();
        depFilter.addRuleToSet(UseDependencyContractRule.INSTANCE);
        if (depProp.equals(StrategyProperties.DEP_ON)) {
            depSpecF = ConditionalFeature.createConditional(depFilter,
                longConst(JavaCardDLCost.DEPENDENCY_CONTRACT));
        } else {
            depSpecF = ConditionalFeature.createConditional(depFilter, inftyConst());
        }

        // final Feature smtF = smtFeature(inftyConst());

        return SumFeature.createSum(
            // splitF,
            // strengthenConstraints,
            // smtF,
            queryF, depSpecF, dispatcher);
    }

    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////
    //
    // Feature terms that handle the computation of costs for taclet
    // applications
    //
    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////

    /**
     * @return the minimal length before the heap term is pulled out in an eequation
     *         length <code>0</code> means no pull out happens at all
     */
    private int getHeapSizeBound() {
        return switch (strategyProperties.getProperty(
            StrategyProperties.HEAP_REDUCTION_OPTIONS_KEY,
            StrategyProperties.HEAP_REDUCTION_NORMAL)) {
            case StrategyProperties.HEAP_REDUCTION_NORMAL ->
                StrategyProperties.HEAP_REDUCTION_NORMAL_BOUND;
            case StrategyProperties.HEAP_REDUCTION_DELAYED ->
                StrategyProperties.HEAP_REDUCTION_DELAYED_BOUND;
            default -> 0;
        };
    }

    private void setupCostComputationF(RuleSetDispatchFeature d) {

        bindRuleSet(d, "semantics_blasting", inftyConst());

        final int pullOutHeapSize = getHeapSizeBound();
        bindRuleSet(d, "pull_out_heap",
            pullOutHeapSize <= 0 ? inftyConst() : pullOutHeap(pullOutHeapSize));
        bindRuleSet(d, "derive_inequality", longConst(HeapSelectCost.DERIVE_INEQUALITY));
        bindRuleSet(d, "simplify_heap_high_costs", inftyConst());

        bindRuleSet(d, "javaIntegerSemantics",
            ifZero(sequentContainsNoPrograms(), longConst(JavaCardDLCost.JAVA_INTEGER_SEMANTICS),
                ifZero(
                    leq(CountBranchFeature.INSTANCE, longConst(1)),
                    longConst(JavaCardDLCost.JAVA_INTEGER_SEMANTICS), inftyConst())));

        setupSelectSimplification(d);

        bindRuleSet(d, "test_gen", inftyConst());
        bindRuleSet(d, "test_gen_empty_modality_hide", inftyConst());
        bindRuleSet(d, "test_gen_quan", inftyConst());
        bindRuleSet(d, "test_gen_quan_num", inftyConst());

        bindRuleSet(d, "simplify_literals",
            // ifZero ( ConstraintStrengthenFeatureUC.create(proof),
            // longConst ( 0 ),
            CostBand.ELIMINATE.cost());

        bindRuleSet(d, "nonDuplicateAppCheckEq", EqNonDuplicateAppFeature.INSTANCE);

        // TODO: rename rule set?
        bindRuleSet(d, "comprehensions",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(JavaCardDLCost.COMPREHENSION)));

        bindRuleSet(d, "comprehensions_high_costs",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(JavaCardDLCost.COMPREHENSION_ENLARGE)));

        bindRuleSet(d, "comprehensions_low_costs",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(JavaCardDLCost.COMPREHENSION_SIMPLIFY)));

        // features influenced by the strategy options
        /*
         * boolean useBlockExpand = strategyProperties.getProperty(
         * StrategyProperties.BLOCK_OPTIONS_KEY). equals(StrategyProperties.BLOCK_EXPAND);
         */

        final String queryAxProp =
            strategyProperties.getProperty(StrategyProperties.QUERYAXIOM_OPTIONS_KEY);
        switch (queryAxProp) {
            case StrategyProperties.QUERYAXIOM_ON ->
                bindRuleSet(d, "query_axiom", CostBand.SOLVE.cost());
            case StrategyProperties.QUERYAXIOM_OFF -> bindRuleSet(d, "query_axiom", inftyConst());
            default -> throw new RuntimeException("Unexpected strategy property " + queryAxProp);
        }

        if (classAxiomApplicationEnabled()) {
            bindRuleSet(d, "classAxiom", longConst(JavaCardDLCost.CLASS_AXIOM));
        } else {
            bindRuleSet(d, "classAxiom", inftyConst());
        }

        /*
         * bindRuleSet ( d, "block_expand", useBlockExpand ? longConst ( 0 ) : inftyConst () );
         */

        // partial inv axiom
        bindRuleSet(d, "partialInvAxiom",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                CostBand.DEFER_STRONG.cost()));

        // inReachableState
        bindRuleSet(d, "inReachableStateImplication",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(JavaCardDLCost.IN_REACHABLE_STATE)));

        // limit observer (must have better priority than "classAxiom")
        bindRuleSet(d, "limitObserver",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                longConst(JavaCardDLCost.LIMIT_OBSERVER)));

        // unlimit observer: a limited observer term is replaced by the unlimited one in two
        // cases. The term has succedent polarity and the observer is not recursive. Or the
        // smallest formula that contains the term is a formula of the antecedent and the
        // definition of the observer is relevant for the sequent. In both cases no taclet has
        // limited the unlimited term on the branch.
        bindRuleSet(d, "unlimitObserver",
            ifZero(NON_RECURSIVE_OBSERVER_WITH_SUCCEDENT_POLARITY,
                add(NonDuplicateAppModPositionFeature.INSTANCE,
                    longConst(JavaCardDLCost.UNLIMIT_OBSERVER)),
                add(SMALLEST_FORMULA_IN_ANTECEDENT, NonDuplicateAppModPositionFeature.INSTANCE,
                    ifZero(ObserverDefinitionRelevantFeature.INSTANCE,
                        longConst(JavaCardDLCost.UNLIMIT_OBSERVER),
                        CostBand.LAST_RESORT.cost()))));

        setupUserTaclets(d);

        setupSystemInvariantSimp(d);

        // chrisg: The following rule, if active, must be applied delta rules.
        if (autoInductionEnabled()) {
            bindRuleSet(d, "auto_induction", JavaCardDLCost.AUTO_INDUCTION); // chrisg
        } else {
            bindRuleSet(d, "auto_induction", inftyConst()); // chrisg
        }

        // chrisg: The following rule is a beta rule that, if active, must have
        // a higher priority than other beta rules.
        if (autoInductionLemmaEnabled()) {
            bindRuleSet(d, "auto_induction_lemma", JavaCardDLCost.AUTO_INDUCTION_LEMMA);
        } else {
            bindRuleSet(d, "auto_induction_lemma", inftyConst());
        }

        bindRuleSet(d, "information_flow_contract_appl", CostBand.LAST_RESORT.cost());

        if (strategyProperties.contains(StrategyProperties.AUTO_INDUCTION_ON)
                || strategyProperties.contains(StrategyProperties.AUTO_INDUCTION_LEMMA_ON)) {
            bindRuleSet(d, "induction_var", 0);
        } else if (!autoInductionEnabled() && !autoInductionLemmaEnabled()) {
            bindRuleSet(d, "induction_var", inftyConst());
        } else {
            bindRuleSet(d, "induction_var", ifZero(
                applyTF(JavaStaticFeatureCollection.instOf("uSub"), IsInductionVariable.INSTANCE),
                longConst(0), inftyConst()));
        }

    }

    private void setupSelectSimplification(final RuleSetDispatchFeature d) {
        bindRuleSet(d, "pull_out_select",
            // pull out select only if it can be simplified
            // (the heap term may not be the base heap or an anon heap
            // function symbol)
            add(applyTF("h",
                not(or(PrimitiveHeapTermFeature.create(heapLDT), anonHeapTermFeature()))),
                ifZero(applyTF(FocusFormulaProjection.create(), ff.update),
                    longConst(HeapSelectCost.PULL_OUT_SELECT_BELOW_UPDATE),
                    longConst(HeapSelectCost.PULL_OUT_SELECT)),
                NonDuplicateAppModPositionFeature.INSTANCE));
        bindRuleSet(d, "apply_select_eq",
            // replace non-simplified select by the skolem constant
            // of the corresponding pull out; at least one select
            // needs to be not simplified yet; additional restrictions
            // in isApproved()
            ifZero(applyTF("s", not(rec(any(), SimplifiedSelectTermFeature.create(heapLDT)))),
                // the applyEq taclet also carries apply_equations, so the dispatch sums the
                // bindings; the tuned sum is HeapSelectCost.APPLY_SELECT_EQ_EFFECTIVE
                longConst(HeapSelectCost.APPLY_SELECT_EQ)));
        bindRuleSet(d, "simplify_select",
            // simplify_select term in pulled out equation (right hand
            // side has to be a skolem constant which has been
            // introduced by a select pull out; left hand side needs
            // to be a select term on a non-base- and
            // non-anon-heap)
            add(isSelectSkolemConstantTerm("sk"),
                applyTF(sub(FocusProjection.create(), 0),
                    not(SimplifiedSelectTermFeature.create(heapLDT))),
                longConst(HeapSelectCost.SIMPLIFY_SELECT)));
        bindRuleSet(d, "simplify_select_concrete", longConst(-6000));
        bindRuleSet(d, "simplify_select_elim_store", longConst(-7000));
        bindRuleSet(d, "apply_auxiliary_eq",
            // replace a skolem constant by its computed value
            add(isSelectSkolemConstantTerm("t1"), longConst(HeapSelectCost.APPLY_AUXILIARY_EQ)));
        // hide an auxiliary equation once the skolem constant has been replaced by its value
        final Feature hideReplacedAuxiliaryEq = add(isSelectSkolemConstantTerm("auxiliarySK"),
            applyTF("result",
                rec(any(),
                    add(SimplifiedSelectTermFeature.create(heapLDT), not(ff.ifThenElse)))),
            not(ContainsTermFeature.create(instOf("result"), instOf("auxiliarySK"),
                RENAMING_TERM_PROPERTY)));

        final int pullOutHeapBound = getHeapSizeBound();
        bindRuleSet(d, "hide_auxiliary_eq",
            pullOutHeapBound <= 0 ? add(hideReplacedAuxiliaryEq, longConst(-5400))
                    : ifZero(hideReplacedAuxiliaryEq, longConst(HeapSelectCost.HIDE_AUXILIARY_EQ),
                        ifZero(isTermAPulledOutHeap(),
                            ifZero(isSkolemConstantUsedElsewhereInSequent(), longConst(-5400),
                                longConst(HIDE_DEFERRAL_COST)),
                            inftyConst())));
        bindRuleSet(d, "hide_auxiliary_eq_const",
            // hide an auxiliary equation once the skolem constant has been replaced by its
            // value
            add(isSelectSkolemConstantTerm("auxiliarySK"),
                longConst(HeapSelectCost.HIDE_AUXILIARY_EQ_CONST)));
    }

    private void setupUserTaclets(RuleSetDispatchFeature d) {
        for (int i = 1; i <= StrategyProperties.USER_TACLETS_NUM; ++i) {
            final String userTacletsProbs =
                strategyProperties.getProperty(StrategyProperties.userTacletsOptionsKey(i));
            if (StrategyProperties.USER_TACLETS_LOW.equals(userTacletsProbs)) {
                bindRuleSet(d, "userTaclets" + i, JavaCardDLCost.USER_TACLET_LOW_PRIORITY);
            } else if (StrategyProperties.USER_TACLETS_HIGH.equals(userTacletsProbs)) {
                bindRuleSet(d, "userTaclets" + i, JavaCardDLCost.USER_TACLET_HIGH_PRIORITY);
            } else {
                bindRuleSet(d, "userTaclets" + i, inftyConst());
            }
        }
    }

    /**
     * Returns the cost that the contracts of a query add to the cost of the query expand rule.
     * The cost is zero unless methods are treated by contracts.
     * <ul>
     * <li>The cost is infinite if a postcondition equates the result with the query on the same
     * arguments and no determines clause contains the result. By the equation the result of
     * each invocation is equal to a query term, and dependency contracts relate these terms.
     * The expansion would replace the query term by a constant to which no dependency contract
     * applies. With a determines clause the information flow contract relates the constants of
     * two expansions.</li>
     * <li>The cost is {@link JavaCardDLCost#QUERY_BY_CONTRACT_OFFSET} if the query has succedent
     * polarity and its contracts specify the result and are not recursive.</li>
     * </ul>
     *
     * @see QueryContract
     */
    private Feature queryContractF() {
        if (!StrategyProperties.METHOD_CONTRACT
                .equals(strategyProperties.getProperty(StrategyProperties.METHOD_OPTIONS_KEY))) {
            return longConst(0);
        }
        final ProjectionToTerm focus = FocusProjection.create();
        final Feature equalToQuery = applyTF(focus,
            queryContractTF(c -> c.equatesResultWithQuery() && !c.determinesResult()));
        final Feature specifiedByContract =
            applyTF(focus, queryContractTF(c -> c.specifiesResult() && !c.recursive()));
        return ifZero(equalToQuery, inftyConst(),
            ifZero(add(specifiedByContract, SuccedentPolarityFeature.INSTANCE),
                longConst(JavaCardDLCost.QUERY_BY_CONTRACT_OFFSET)));
    }

    /**
     * Returns a term feature that returns zero cost for a query whose contracts have the
     * property, and infinite cost for any other term.
     */
    private TermFeature queryContractTF(Predicate<QueryContract> property) {
        final Services services = getServices();
        return TermPredicateTermFeature.create(term -> term.op() instanceof IProgramMethod query
                && property.test(QueryContract.of(query, services)));
    }

    private Feature pullOutHeap(int minHeapSizeForPullout) {
        final TermFeature chain =
            TermPredicateTermFeature.create(
                t -> getHeapTermSize(t, minHeapSizeForPullout) >= minHeapSizeForPullout);
        final Feature updateValue = applyTF(FocusProjection.create(1), ff.elemUpdate);
        return add(applyTF(FocusProjection.create(), chain), updateValue, longConst(-30000));
    }


    /**
     * @param t a term describing a heap
     * @param bound the heap length at which a pullout will be performed (and we can stop counting)
     * @return the number of nested heap operations (max value is that of <code>bound</code>)
     */
    private int getHeapTermSize(Term t, int bound) {
        int length = 0;
        while (length < bound && t.arity() > 0
                && (t.op() == heapLDT.getStore() || t.op() == heapLDT.getCreate()
                        || t.op() == heapLDT.getAnon())) {
            length++;
            t = t.sub(0);
        }
        return length;
    }

    /**
     * Defers application of hiding equations. It is realised as a finite cost so that
     * the rule is deferred and not abandoned in the approval stage.
     */
    private static final long HIDE_DEFERRAL_COST = 30000;

    /**
     * cheap check if the equation to be hidden is of the required shape
     * this check is cheap and run before the more expensive check whether the skolem constant still
     * occurs in the sequent
     *
     * @return we only want to hid equations that describe a heap and were the result of a former
     *         pullout
     */
    private Feature isTermAPulledOutHeap() {
        return add(applyTF("result", op(heapLDT.getStore())),
            applyTF("auxiliarySK", add(constantTermFeature(),
                TermPredicateTermFeature.create(t -> t.op() instanceof Function f
                        && f.isSkolemConstant()))));
    }

    /**
     * expensive check ensuring that the Skolem constant of the equation to be hidden is no longer
     * in the sequent
     */
    private Feature isSkolemConstantUsedElsewhereInSequent() {
        final TermBuffer sf = new TermBuffer();
        return add(sequentContainsNoPrograms(),
            sum(sf, SequentFormulasGenerator.sequent(),
                or(JavaStaticFeatureCollection.eq(sf, FocusFormulaProjection.create()),
                    not(ContainsTermFeature.create(sf, instOf("auxiliarySK"),
                        RENAMING_TERM_PROPERTY)))));
    }

    private void setupSystemInvariantSimp(RuleSetDispatchFeature d) {
        bindRuleSet(d, "system_invariant",
            ifZero(MatchedAssumesFeature.create(), add(applyTF("negLit", tf.negLiteral),
                applyTFNonStrict("nonNegLit", tf.nonNegLiteral))));
    }

    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////
    //
    // Queries for the active taclet options
    //
    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////

    private boolean classAxiomDelayedApplication() {
        String classAxiomSetting =
            strategyProperties.getProperty(StrategyProperties.CLASS_AXIOM_OPTIONS_KEY);
        return StrategyProperties.CLASS_AXIOM_DELAYED.equals(classAxiomSetting);
    }

    private boolean classAxiomApplicationEnabled() {
        String classAxiomSetting =
            strategyProperties.getProperty(StrategyProperties.CLASS_AXIOM_OPTIONS_KEY);
        return !StrategyProperties.CLASS_AXIOM_OFF.equals(classAxiomSetting);
    }

    private boolean autoInductionEnabled() { // chrisg
        // Negated!
        return !StrategyProperties.AUTO_INDUCTION_OFF.equals(
            strategyProperties.getProperty(StrategyProperties.AUTO_INDUCTION_OPTIONS_KEY));
    }

    private boolean autoInductionLemmaEnabled() { // chrisg
        final String prop =
            strategyProperties.getProperty(StrategyProperties.AUTO_INDUCTION_OPTIONS_KEY);
        return prop.equals(StrategyProperties.AUTO_INDUCTION_LEMMA_ON)
                || prop.equals(StrategyProperties.AUTO_INDUCTION_RESTRICTED);
        /*
         * return StrategyProperties.AUTO_INDUCTION_LEMMA_ON.equals ( strategyProperties.getProperty
         * ( StrategyProperties.AUTO_INDUCTION_OPTIONS_KEY ) );
         */
    }

    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////
    //
    // Feature terms that handle the approval of complete taclet applications
    //
    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////

    protected Feature setupApprovalF() {
        final Feature depSpecF;
        final String depProp = strategyProperties.getProperty(StrategyProperties.DEP_OPTIONS_KEY);
        final SetRuleFilter depFilter = new SetRuleFilter();
        depFilter.addRuleToSet(UseDependencyContractRule.INSTANCE);
        if (depProp.equals(StrategyProperties.DEP_ON)) {
            depSpecF = ConditionalFeature.createConditional(depFilter,
                ifZero(new DependencyContractFeature(),
                    longConst(JavaCardDLCost.DEPENDENCY_CONTRACT), inftyConst()));
        } else {
            depSpecF = ConditionalFeature.createConditional(depFilter, inftyConst());
        }

        return depSpecF; // add(NonDuplicateAppFeature.INSTANCE, depSpecF);
    }

    private void setupApprovalDispatcher(RuleSetDispatchFeature d) {

        // Only derive a disequality that is not known yet. The same disequality follows from
        // every location the two objects read differently, so a duplicate-application check does
        // not recognise those derivations as duplicates: their instantiations differ while their
        // conclusion does not. Comparing the conclusion against the succedent does.
        final TermBuffer succedentFormula = new TermBuffer();
        final TermBuffer firstObject = new TermBuffer();
        final TermBuffer secondObject = new TermBuffer();
        bindRuleSet(d, "derive_inequality",
            let(firstObject, instOf("o"), let(secondObject, instOf("o2"),
                sum(succedentFormula, SequentFormulasGenerator.succedent(),
                    not(applyTF(succedentFormula,
                        or(opSub(Equality.EQUALS, JavaStaticFeatureCollection.eq(firstObject),
                            JavaStaticFeatureCollection.eq(secondObject)),
                            opSub(Equality.EQUALS, JavaStaticFeatureCollection.eq(secondObject),
                                JavaStaticFeatureCollection.eq(firstObject)))))))));
        bindRuleSet(d, "inReachableStateImplication", NonDuplicateAppModPositionFeature.INSTANCE);
        bindRuleSet(d, "limitObserver", NonDuplicateAppModPositionFeature.INSTANCE);
        // the definition can become relevant after the cost was computed
        bindRuleSet(d, "unlimitObserver",
            add(NonDuplicateAppModPositionFeature.INSTANCE,
                or(NON_RECURSIVE_OBSERVER_WITH_SUCCEDENT_POLARITY,
                    ObserverDefinitionRelevantFeature.INSTANCE)));
        bindRuleSet(d, "partialInvAxiom", NonDuplicateAppModPositionFeature.INSTANCE);

        final int pullOutHeapBound = getHeapSizeBound();
        if (pullOutHeapBound > 0) {
            bindRuleSet(d, "hide_auxiliary_eq",
                ifZero(isSelectSkolemConstantTerm("auxiliarySK"), longConst(0),
                    isSkolemConstantUsedElsewhereInSequent()));
        }

        setupClassAxiomApproval(d);

        bindRuleSet(d, "apply_select_eq",
            add(isInstantiated("s"), isInstantiated("t1"),
                or(applyTF("s", rec(any(), SimplifiedSelectTermFeature.create(heapLDT))),
                    add(NoSelfApplicationFeature.create(), isSelectSkolemConstantTerm("t1")))));
        bindRuleSet(d, "apply_auxiliary_eq",
            add(NoSelfApplicationFeature.create(), isInstantiated("s"),
                applyTF("s",
                    rec(any(),
                        add(SimplifiedSelectTermFeature.create(heapLDT), not(ff.ifThenElse)))),
                not(ContainsTermFeature.create(instOf("s"), instOf("t1"),
                    RENAMING_TERM_PROPERTY))));

    }

    private void setupClassAxiomApproval(final RuleSetDispatchFeature d) {
        // isInstantiated approves also when sv_heap does not occur
        if (classAxiomApplicationEnabled()) {
            TermBuffer tb = new TermBuffer();
            final Feature needsInstantiation = SVNeedsInstantiation.create("sv_heap");
            /*
             * if 'sv_heap' is present and instantiated, allow application only if the heap used to
             * instantiate 'sv_heap' still occurs in the sequent. Otherwise, this was a rather
             * short-lived heap term which has been rewritten since. Hence, we discard it to avoid
             * too many most likely useless applications.
             */
            final Feature approveInst = ifZero(isInstantiated("sv_heap"),
                /*
                 * the sum expression is 0 if the heap does not occur and infinite if it does occur,
                 * the outer 'not' then ensures that the costs are infinite in the first and 0 in
                 * the latter case
                 */
                not(sum(tb, HeapGenerator.INSTANCE, not(
                    JavaStaticFeatureCollection.eq(JavaStaticFeatureCollection.instOf("sv_heap"),
                        tb)))));

            if (classAxiomDelayedApplication()) {
                bindRuleSet(d, "classAxiom", add(sequentContainsNoPrograms(),
                    /*
                     * can be applied if sv_heap is instantiated or not present
                     */
                    not(needsInstantiation), approveInst));// , NonDuplicateAppFeature.INSTANCE));
            } else {
                bindRuleSet(d, "classAxiom", add(
                    /*
                     * can be applied if sv_heap is instantiated or not present
                     */
                    not(needsInstantiation), approveInst));// , NonDuplicateAppFeature.INSTANCE));
            }
        } else {
            bindRuleSet(d, "classAxiom", inftyConst());
        }
    }

    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////
    //
    // Feature terms that handle the instantiation of incomplete taclet
    // applications
    //
    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////

    private void setupInstantiationF(RuleSetDispatchFeature d) {
        enableInstantiate();

        setClassAxiomInstantiation(d);

        disableInstantiate();
    }

    private void setClassAxiomInstantiation(final RuleSetDispatchFeature d) {
        // class axioms
        final TermBuffer heapVar = new TermBuffer();
        final Feature needsInstantiation = SVNeedsInstantiation.create("sv_heap");

        final Feature heapInstantiator = ifZero(needsInstantiation,
            forEach(heapVar, HeapGenerator.INSTANCE_EXCLUDE_UPDATES,
                add(instantiate("sv_heap", heapVar),
                    // prefer simpler heap terms before more
                    // complicated ones
                    applyTF(heapVar, rec(not(tf.atom), longTermConst(10))))),
            longConst(0));

        bindRuleSet(d, "classAxiom", heapInstantiator);
    }


    @Override
    public @NonNull Name name() {
        return new Name(JAVA_CARD_DL_STRATEGY);
    }

    /**
     * Evaluate the cost of a <code>RuleApp</code>.
     *
     * @param app rule application
     * @param pio corresponding {@link PosInOccurrence}
     * @param goal corresponding goal
     * @param mState the {@link MutableState} to query for information like current value of
     *        {@link TermBuffer}s or
     *        {@link ChoicePoint}s
     * @return the cost of the rule application expressed as a <code>RuleAppCost</code> object.
     *         <code>TopRuleAppCost.INSTANCE</code> indicates that the rule shall not be applied at
     *         all (it is discarded by the strategy).
     */
    @Override
    public RuleAppCost computeCost(@NonNull RuleApp app,
            @NonNull PosInOccurrence pio,
            ProofGoal<?> goal,
            @NonNull MutableState mState) {
        final long time = PerfScope.start();
        try {
            return costComputationF.computeCost(app, pio, goal, mState);
        } finally {
            PerfScope.stop(PERF_COMPUTE, time);
        }
    }

    /**
     * Re-Evaluate a <code>RuleApp</code>. This method is called immediately before a rule is really
     * applied
     *
     * @param app the rule application
     * @param pio the position in occurrence
     * @param goal the goal
     * @return true iff the rule should be applied, false otherwise
     */
    @Override
    public final boolean isApprovedApp(RuleApp app,
            PosInOccurrence pio, Goal goal) {
        final long time = PerfScope.start();
        try {
            return !(approvalF.computeCost(app, pio, goal,
                new MutableState()) == TopRuleAppCost.INSTANCE);
        } finally {
            PerfScope.stop(PERF_APPROVE, time);
        }
    }

    @Override
    public RuleAppCost instantiateApp(RuleApp app,
            PosInOccurrence pio, Goal goal,
            MutableState mState) {
        final long time = PerfScope.start();
        try {
            return instantiationF.computeCost(app, pio, goal, mState);
        } finally {
            PerfScope.stop(PERF_INSTANTIATE, time);
        }
    }

    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////
    //
    // Termfeatures: characterisations of terms and formulas
    //
    // //////////////////////////////////////////////////////////////////////////
    // //////////////////////////////////////////////////////////////////////////

    @Override
    public boolean isStopAtFirstNonCloseableGoal() {
        return strategyProperties.getProperty(StrategyProperties.STOPMODE_OPTIONS_KEY)
                .equals(StrategyProperties.STOPMODE_NONCLOSE);
    }

    @Override
    public boolean isResponsibleFor(IBuiltInRule<Goal> rule) {
        return rule instanceof QueryExpand || rule instanceof UseDependencyContractRule;
    }
}
