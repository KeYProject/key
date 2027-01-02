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

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public final class ContractAxiom extends ClassAxiom {

    private final String name;
    private final IObserverFunction target;
    private final KeYJavaType kjt;
    private final @Nullable ModifierKind visibility;
    private final JTerm originalPre;
    private final JTerm originalFreePre;
    private final JTerm originalPost;
    private final JTerm originalFreePost;
    private final @Nullable JTerm originalMby;
    private final @Nullable LocationVariable originalSelfVar;
    private final LocationVariable originalResultVar;
    private final ImmutableList<LocationVariable> originalParamVars;
    private final Map<LocationVariable, LocationVariable> atPreVars;

    public ContractAxiom(String name, IObserverFunction target, KeYJavaType kjt,
            @Nullable ModifierKind visibility, JTerm pre, JTerm freePre, JTerm post, JTerm freePost,
            @Nullable JTerm mby, Map<LocationVariable, LocationVariable> atPreVars,
            @Nullable LocationVariable selfVar,
            LocationVariable resultVar, ImmutableList<LocationVariable> paramVars) {
        this(name, null, target, kjt, visibility, pre, freePre, post, freePost, mby, atPreVars,
            selfVar, resultVar, paramVars);
    }

    public ContractAxiom(String name, @Nullable String displayName, IObserverFunction target,
            KeYJavaType kjt,
            @Nullable ModifierKind visibility, JTerm originalPre, JTerm originalFreePre,
            JTerm originalPost, JTerm originalFreePost, @Nullable JTerm originalMby,
            Map<LocationVariable, LocationVariable> atPreVars, @Nullable LocationVariable selfVar,
            LocationVariable resultVar, ImmutableList<LocationVariable> paramVars) {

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
        return new ContractAxiom(name, displayName, target, kjt, visibility, op.apply(originalPre),
            op.apply(originalFreePre), op.apply(originalPost), op.apply(originalFreePost),
            originalMby == null ? null : op.apply(originalMby), atPreVars, originalSelfVar,
            originalResultVar, originalParamVars);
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
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        // static contracts legitimately pass a null self variable and absent measure-by clauses;
        // the callee generateContractAxiomTaclets handles both as null
        ImmutableSet<Taclet> conds = TG.generateContractAxiomTaclets(tacletName, originalPre,
            originalFreePre, originalPost, originalFreePost, originalMby, kjt, target, heaps, self,
            originalResultVar, atPreVars, originalParamVars, toLimit, isAppliedOnce,
            satisfiabilityGuard,
            services);
        return conds;
    }

    @Override
    public boolean equals(@Nullable Object o) {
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
    public @Nullable ModifierKind getVisibility() {
        return visibility;
    }

}
