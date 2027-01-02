/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.util.List;
import java.util.Map;
import java.util.function.Predicate;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.tacletbuilder.TacletGenerator;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.Name;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;


/**
 * An axiom that makes a contract available as a rewrite rule during proof search.
 */
public final class ContractAxiom extends ClassAxiom {

    private final String name;
    private final IObserverFunction target;
    private final KeYJavaType kjt;
    private final ModifierKind visibility;
    private final JTerm originalPre;
    private final JTerm originalFreePre;
    private final JTerm originalPost;
    private final JTerm originalFreePost;
    private final JTerm originalMby;
    private final LocationVariable originalSelfVar;
    private final LocationVariable originalResultVar;
    private final ImmutableList<LocationVariable> originalParamVars;
    private final Map<LocationVariable, LocationVariable> atPreVars;
    /**
     * The contract for which this axiom was generated, or {@code null} if it is not tied to a
     * single contract. It is used to restrict the use of the axiom by the contract order.
     */
    private final FunctionalOperationContract contract;

    /**
     * @deprecated use
     *             {@link #ContractAxiom(FunctionalOperationContract, String, IObserverFunction, KeYJavaType, ModifierKind, JTerm, JTerm, JTerm, JTerm, JTerm, Map, LocationVariable, LocationVariable, ImmutableList)}
     *             and pass the originating contract, so that the contract-order condition can be
     *             attached.
     */
    @Deprecated
    public ContractAxiom(String name, IObserverFunction target, KeYJavaType kjt,
            ModifierKind visibility, JTerm pre, JTerm freePre, JTerm post, JTerm freePost,
            JTerm mby, Map<LocationVariable, LocationVariable> atPreVars, LocationVariable selfVar,
            LocationVariable resultVar, ImmutableList<LocationVariable> paramVars) {
        this((FunctionalOperationContract) null, name, target, kjt, visibility, pre, freePre,
            post, freePost, mby, atPreVars, selfVar, resultVar, paramVars);
    }

    /**
     * Creates a contract axiom for the given contract (used for the contract-order condition).
     */
    public ContractAxiom(FunctionalOperationContract contract, String name,
            IObserverFunction target, KeYJavaType kjt,
            ModifierKind visibility, JTerm pre, JTerm freePre, JTerm post, JTerm freePost,
            JTerm mby, Map<LocationVariable, LocationVariable> atPreVars, LocationVariable selfVar,
            LocationVariable resultVar, ImmutableList<LocationVariable> paramVars) {
        this(contract, name, null, target, kjt, visibility, pre, freePre, post, freePost, mby,
            atPreVars, selfVar, resultVar, paramVars);
    }

    /**
     * @deprecated use
     *             {@link #ContractAxiom(FunctionalOperationContract, String, String, IObserverFunction, KeYJavaType, ModifierKind, JTerm, JTerm, JTerm, JTerm, JTerm, Map, LocationVariable, LocationVariable, ImmutableList)}
     *             and pass the originating contract.
     */
    @Deprecated
    public ContractAxiom(String name, String displayName, IObserverFunction target, KeYJavaType kjt,
            ModifierKind visibility, JTerm originalPre, JTerm originalFreePre,
            JTerm originalPost, JTerm originalFreePost, JTerm originalMby,
            Map<LocationVariable, LocationVariable> atPreVars, LocationVariable selfVar,
            LocationVariable resultVar, ImmutableList<LocationVariable> paramVars) {
        this(null, name, displayName, target, kjt, visibility, originalPre, originalFreePre,
            originalPost, originalFreePost, originalMby, atPreVars, selfVar, resultVar,
            paramVars);
    }

    /**
     * Creates a contract axiom with an explicit display name for the given contract.
     */
    public ContractAxiom(FunctionalOperationContract contract, String name, String displayName,
            IObserverFunction target, KeYJavaType kjt,
            ModifierKind visibility, JTerm originalPre, JTerm originalFreePre,
            JTerm originalPost, JTerm originalFreePost, JTerm originalMby,
            Map<LocationVariable, LocationVariable> atPreVars, LocationVariable selfVar,
            LocationVariable resultVar, ImmutableList<LocationVariable> paramVars) {

        this.contract = contract;
        assert name != null;
        assert kjt != null;
        assert target != null;
        assert originalPre.sort() == JavaDLTheory.FORMULA;
        assert originalPost.sort() == JavaDLTheory.FORMULA;
        assert (selfVar == null) == target.isStatic();
        this.name = name;
        this.target = target;
        this.kjt = kjt;
        this.visibility = visibility;
        this.originalPre = originalPre;
        this.originalFreePre = originalFreePre;
        this.originalPost = originalPost;
        this.originalFreePost = originalFreePost;
        this.originalMby = originalMby;
        this.originalSelfVar = selfVar;
        this.originalResultVar = resultVar;
        this.originalParamVars = paramVars;
        this.atPreVars = atPreVars;
        this.displayName = displayName;
    }

    @Override
    public ContractAxiom map(UnaryOperator<JTerm> op, Services services) {
        return new ContractAxiom(contract, name, displayName, target, kjt, visibility,
            op.apply(originalPre),
            op.apply(originalFreePre), op.apply(originalPost), op.apply(originalFreePost),
            op.apply(originalMby), atPreVars, originalSelfVar, originalResultVar,
            originalParamVars);
    }

    @Override
    public ImmutableSet<Taclet> getTaclets(ImmutableSet<Pair<Sort, IObserverFunction>> toLimit,
            Services services) {
        return getTaclets(toLimit, false, services);
    }

    /**
     * @param isAppliedOnce whether the axiom is applied only once to each term
     * @see #getTaclets(ImmutableSet, Services)
     */
    public ImmutableSet<Taclet> getTaclets(ImmutableSet<Pair<Sort, IObserverFunction>> toLimit,
            boolean isAppliedOnce, Services services) {

        final boolean satisfiabilityGuard = true; // XXX
        List<LocationVariable> heaps = HeapContext.getModifiableHeaps(services, false);
        LocationVariable self = (!target.isStatic() ? originalSelfVar : null);

        Name tacletName = MiscTools.toValidTacletName(name);
        TacletGenerator TG = TacletGenerator.getInstance();
        return TG.generateContractAxiomTaclets(tacletName, originalPre, originalFreePre,
            originalPost, originalFreePost, originalMby, kjt, target, heaps, self,
            originalResultVar, atPreVars, originalParamVars, toLimit, isAppliedOnce,
            satisfiabilityGuard, contract == null ? null : contract.getName(), services);
    }

    @Override
    public boolean equals(Object o) {
        if (o == null || this.getClass() != o.getClass()) {
            return false;
        }
        final ContractAxiom other = (ContractAxiom) o;

        if (!name.equals(other.name)) {
            return false;
        }
        if (!target.equals(other.target)) {
            return false;
        }
        return kjt.equals(other.kjt);
    }

    @Override
    public int hashCode() {
        return 17 * (name.hashCode() + 17 * target.hashCode());
    }

    @Override
    public ImmutableSet<Pair<Sort, IObserverFunction>> getUsedObservers(Services services,
            Predicate<JTerm> isCollected) {
        final ImmutableSet<Pair<Sort, IObserverFunction>> result =
            MiscTools.collectObservers(originalPre, isCollected)
                    .union(MiscTools.collectObservers(originalPost, isCollected))
                    .union(MiscTools.collectObservers(originalFreePre, isCollected))
                    .union(MiscTools.collectObservers(originalFreePost, isCollected));
        return originalMby == null ? result
                : result.union(MiscTools.collectObservers(originalMby, isCollected));
    }

    /** Returns the variable for {@code \result}. */
    public LocationVariable getResultVar() {
        return originalResultVar;
    }

    @Override
    public String getName() {
        return name;
    }

    @Override
    public IObserverFunction getTarget() {
        return target;
    }

    @Override
    public KeYJavaType getKJT() {
        return kjt;
    }

    @Override
    public ModifierKind getVisibility() {
        return visibility;
    }

}
