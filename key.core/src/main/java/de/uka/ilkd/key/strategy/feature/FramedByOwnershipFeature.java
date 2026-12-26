/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.ldt.LocSetLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.AbstractContractRuleApp;
import de.uka.ilkd.key.rule.IBuiltInRuleApp;
import de.uka.ilkd.key.rule.UseDependencyContractRule;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.HeapContext;

import org.key_project.logic.op.Operator;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.TopRuleAppCost;
import org.key_project.prover.strategy.costbased.feature.BinaryFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.VolatileCost;
import org.key_project.prover.strategy.costbased.termProjection.TermBuffer;
import org.key_project.prover.strategy.costbased.termfeature.EqTermFeature;
import org.key_project.prover.strategy.costbased.termfeature.TermFeature;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static org.key_project.prover.strategy.StaticFeatureCollection.opSub;
import static org.key_project.prover.strategy.StaticFeatureCollection.or;

/**
 * Returns zero cost if the rule application is a dependency contract application whose frame
 * condition follows from ownership. Returns infinite cost otherwise.
 *
 * <p>
 * A dependency contract application relates an observer on a heap to the observer on an
 * earlier heap, the step. Its frame condition states that the locations changed between the two
 * heaps are disjoint from the dependency set of the observer. The condition follows from
 * ownership if the dependency set is the footprint {@code repfp(y)} or
 * {@code createdRepfp(h, y)} of an object, and each changed location set is one of the
 * following:
 * </p>
 * <ul>
 * <li>the empty set;</li>
 * <li>a footprint of the same kind of an object {@code x}, where the antecedent contains
 * {@code undom(x, y)} or {@code undom(y, x)};</li>
 * <li>a single location of an object {@code x}, where the antecedent contains {@code undom}
 * for the two objects or {@code dominates(x, y)}.</li>
 * </ul>
 * <p>
 * Only observers with one heap and one state are handled.
 * </p>
 */
// The result depends on the antecedent, on the equations for heap constants and on the
// dependency contracts applied before.
@VolatileCost
@NullMarked
public final class FramedByOwnershipFeature extends BinaryFeature {
    private final Operator repfp;
    private final Operator createdRepfp;

    /** The object with a changed location or a changed footprint. */
    private final TermBuffer changedObject = new TermBuffer();
    /** The object whose footprint is the dependency set. */
    private final TermBuffer observedObject = new TermBuffer();
    /** Accepts {@code undom} applied to the two objects, in either order. */
    private final TermFeature undomOfObjects;
    /**
     * Accepts {@code undom} applied to the two objects, in either order, and {@code dominates}
     * applied to the changed and the observed object.
     */
    private final TermFeature undomOrDominating;

    private FramedByOwnershipFeature(Operator repfp, Operator createdRepfp, Operator undom,
            Operator dominates) {
        this.repfp = repfp;
        this.createdRepfp = createdRepfp;
        final TermFeature changed = EqTermFeature.create(changedObject, RENAMING_TERM_PROPERTY);
        final TermFeature observed = EqTermFeature.create(observedObject, RENAMING_TERM_PROPERTY);
        undomOfObjects = or(opSub(undom, changed, observed), opSub(undom, observed, changed));
        undomOrDominating = or(undomOfObjects, opSub(dominates, changed, observed));
    }

    /**
     * Creates the feature for the function symbols of a proof.
     *
     * @param repfp the footprint of an object
     * @param createdRepfp the footprint of an object restricted to the created objects of a heap
     * @param undom the predicate for two objects of which none dominates the other
     * @param dominates the predicate for an object that owns another object transitively
     * @return the feature
     */
    public static Feature create(Operator repfp, Operator createdRepfp, Operator undom,
            Operator dominates) {
        return new FramedByOwnershipFeature(repfp, createdRepfp, undom, dominates);
    }

    @Override
    protected boolean filter(RuleApp app, PosInOccurrence pos, ProofGoal<?> p_goal,
            MutableState mState) {
        if (pos == null || !(app.rule() instanceof UseDependencyContractRule)) {
            return false;
        }
        final Goal goal = (Goal) p_goal;
        final Services services = goal.proof().getServices();
        final JTerm focus = (JTerm) pos.subTerm();
        if (!(focus.op() instanceof IObserverFunction target)
                || target.getHeapCount(services) != 1 || target.getStateCount() != 1) {
            return false;
        }
        final Contract contract = dependencyContract(app, target, focus, services);
        // The symbol of the dependency set does not depend on the heap. It is tested before
        // the step is searched for in the sequent.
        if (contract == null) {
            return false;
        }
        final JTerm contractDep =
            dependencySet(contract, target, focus, focus.sub(0), services);
        if (contractDep == null || !isFootprint(contractDep)) {
            return false;
        }
        final IBuiltInRuleApp builtInApp = (IBuiltInRuleApp) app;
        final List<LocationVariable> appHeapContext = builtInApp.getHeapContext();
        final List<LocationVariable> heapContext = appHeapContext != null ? appHeapContext
                : HeapContext.getModifiableHeaps(services, false);
        final PosInOccurrence step =
            UseDependencyContractRule.chooseStep(pos, goal, heapContext, services);
        if (step == null) {
            return false;
        }
        final JTerm stepHeap = (JTerm) step.subTerm().sub(0);
        final Pair<JTerm, ImmutableList<PosInOccurrence>> changedLocs = UseDependencyContractRule
                .getChangedLocsForStep(focus.sub(0), stepHeap, goal.sequent(), services);
        final JTerm dep = dependencySet(contract, target, focus, stepHeap, services);
        return changedLocs != null && dep != null
                && isDisjointByOwnership(changedLocs.first, dep, goal.sequent(), mState, services);
    }

    /**
     * Returns the dependency contract the rule uses for the observer, or {@code null} if there
     * is none.
     */
    private static @Nullable Contract dependencyContract(RuleApp app, IObserverFunction target,
            JTerm focus, Services services) {
        if (app instanceof AbstractContractRuleApp<?> contractApp
                && contractApp.getInstantiation() != null) {
            return contractApp.getInstantiation();
        }
        final KeYJavaType kjt = target.isStatic() ? target.getContainerType()
                : services.getJavaInfo().getKeYJavaType(focus.sub(1).sort());
        if (kjt == null) {
            return null;
        }
        final ImmutableSet<Contract> contracts =
            UseDependencyContractRule.getApplicableContracts(services, kjt, target);
        return contracts.isEmpty() ? null : contracts.iterator().next();
    }

    /** Returns the dependency set of the observer term on the given heap. */
    private static @Nullable JTerm dependencySet(Contract contract, IObserverFunction target,
            JTerm focus, JTerm heapTerm, Services services) {
        final int firstParam = target.isStatic() ? 1 : 2;
        final @Nullable JTerm selfTerm = target.isStatic() ? null : focus.sub(1);
        ImmutableList<JTerm> paramTerms = ImmutableList.nil();
        for (int i = firstParam; i < focus.arity(); i++) {
            paramTerms = paramTerms.append(focus.sub(i));
        }
        final LocationVariable heap =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT").getHeap();
        return contract.getDep(heap, false, heapTerm, selfTerm, paramTerms, null, services);
    }

    /** Returns true if the location set is the footprint of an object. */
    private boolean isFootprint(JTerm locs) {
        return locs.op() == repfp || locs.op() == createdRepfp;
    }

    /**
     * Returns true if ownership shows that the changed locations and the dependency set are
     * disjoint.
     */
    private boolean isDisjointByOwnership(JTerm changedLocs, JTerm dep, Sequent sequent,
            MutableState mState, Services services) {
        if (!isFootprint(dep)) {
            return false;
        }
        observedObject.setContent(dep.sub(dep.arity() - 1), mState);
        final LocSetLDT locSetLDT = services.getTypeConverter().getLocSetLDT();
        for (JTerm locs : services.getTermBuilder().unionToSet(changedLocs)) {
            final TermFeature ownership;
            if (locs.op() == locSetLDT.getEmpty()) {
                continue;
            } else if (locs.op() == dep.op()) {
                changedObject.setContent(locs.sub(locs.arity() - 1), mState);
                ownership = undomOfObjects;
            } else if (locs.op() == locSetLDT.getSingleton()
                    && locs.sub(0).op() == locSetLDT.getPair()) {
                changedObject.setContent(locs.sub(0).sub(0), mState);
                ownership = undomOrDominating;
            } else {
                return false;
            }
            if (!isInAntecedent(ownership, sequent, mState, services)) {
                return false;
            }
        }
        return true;
    }

    /** Returns true if the term feature accepts a formula of the antecedent. */
    private static boolean isInAntecedent(TermFeature feature, Sequent sequent,
            MutableState mState, Services services) {
        for (SequentFormula formula : sequent.antecedent()) {
            if (!(feature.compute(formula.formula(), mState,
                services) instanceof TopRuleAppCost)) {
                return true;
            }
        }
        return false;
    }
}
