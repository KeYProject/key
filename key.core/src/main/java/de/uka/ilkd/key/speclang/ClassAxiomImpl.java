/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;


import java.util.Objects;
import java.util.function.Predicate;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.OpCollector;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.tacletbuilder.TacletGenerator;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.Name;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.RuleSet;
import org.key_project.util.collection.*;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Represents an axiom specified in a class.
 *
 * @author bruns
 *
 */
@NullMarked
public final class ClassAxiomImpl extends ClassAxiom {


    private final String name;
    private final KeYJavaType kjt;
    private final @Nullable ModifierKind visibility;
    private final JTerm originalRep;
    private final @Nullable LocationVariable originalSelfVar;

    /**
     * JML axioms may not be declared static, but they may be used like static specifications. This
     * is the case when it does not refer to an instance.
     */
    private final boolean isStatic;


    public ClassAxiomImpl(String name, KeYJavaType kjt, @Nullable ModifierKind visibility,
            JTerm rep,
            @Nullable LocationVariable selfVar) {
        assert name != null;
        assert kjt != null;
        this.name = name;
        this.kjt = kjt;
        this.visibility = visibility;
        this.originalRep = rep;
        this.originalSelfVar = selfVar;
        final OpCollector oc = new OpCollector();
        originalRep.execPostOrder(oc);
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        // contains() delegates to HashSet.contains(), which is null-tolerant: static axioms have
        // no self variable
        final boolean containsSelf = oc.contains(originalSelfVar);
        this.isStatic = !containsSelf;
    }


    public ClassAxiomImpl(String name, @Nullable String displayName, KeYJavaType kjt,
            @Nullable ModifierKind visibility, JTerm rep, @Nullable LocationVariable selfVar) {
        this(name, kjt, visibility, rep, selfVar);
        this.displayName = displayName;
    }

    @Override
    public ClassAxiomImpl map(UnaryOperator<JTerm> op, Services services) {
        return new ClassAxiomImpl(name, name, kjt, visibility, op.apply(originalRep),
            originalSelfVar);
    }


    @Override
    public boolean equals(@Nullable Object o) {
        if (o == null || this.getClass() != o.getClass()) {
            return false;
        }
        final ClassAxiomImpl other = (ClassAxiomImpl) o;

        if (isStatic != other.isStatic) {
            return false;
        }
        if (!name.equals(other.name)) {
            return false;
        }
        if (!kjt.equals(other.kjt)) {
            return false;
        }
        if (originalSelfVar != null) {
            // not interested in names
            if (other.originalSelfVar == null) {
                return false;
            } else {
                return Objects.requireNonNull(originalSelfVar.getKeYJavaType(),
                    "no self variable type")
                        .equals(Objects.requireNonNull(other.originalSelfVar.getKeYJavaType(),
                            "no self variable type"));
            }
        }
        return true;
    }

    @Override
    public int hashCode() {
        return 17 * (name.hashCode() + 17 * kjt.hashCode()) + (isStatic ? 13 : 7);
    }

    @Override
    public String getName() {
        return name;
    }



    @Override
    public KeYJavaType getKJT() {
        return kjt;
    }


    @Override
    public @Nullable ModifierKind getVisibility() {
        return visibility;
    }


    @Override
    public ImmutableSet<Taclet> getTaclets(ImmutableSet<Pair<Sort, IObserverFunction>> toLimit,
            Services services) {
        ImmutableList<LocationVariable> replaceVars = ImmutableList.nil();
        replaceVars = replaceVars.append(Objects.requireNonNull(
            services.getTypeConverter().getHeapLDT(), "heap LDT").getHeap());
        if (!isStatic) {
            replaceVars = replaceVars.append(Objects.requireNonNull(originalSelfVar,
                "no self variable for instance axiom"));
        }
        JTerm rep = services.getTermBuilder().convertToFormula(originalRep);
        TacletGenerator TG = TacletGenerator.getInstance();
        ImmutableSet<Taclet> taclets = DefaultImmutableSet.nil();
        final int c = classAxiomNumber(services);
        final String namePP = "Class axiom " + c + " in " + kjt.getFullName();
        final Name tacletName = MiscTools.toValidTacletName(namePP);
        final RuleSet ruleSet = new RuleSet(new Name("classAxiom"));
        return taclets
                .add(TG.generateAxiomTaclet(tacletName, rep, replaceVars, kjt, ruleSet, services));
    }

    /**
     * This axiom's stable, order-independent number among the class axioms declared in its type.
     * Derived from the axioms' content (not from a proof-global counter), so the generated taclet
     * name is reproducible across runs, reloads and prune-and-redo (#3851). See
     * {@link ContentOrderNumbering}.
     *
     * @param services used to look up the sibling class axioms of this type
     * @return this axiom's content-order number
     */
    private int classAxiomNumber(Services services) {
        ImmutableList<ClassAxiomImpl> group = ImmutableList.<ClassAxiomImpl>nil().prepend(this);
        for (ClassAxiom ax : services.getSpecificationRepository().getClassAxiomsForType(kjt)) {
            if (ax instanceof ClassAxiomImpl impl) {
                group = group.prepend(impl);
            }
        }
        return new ContentOrderNumbering<>(group, ClassAxiomImpl::contentKey).numberOf(this);
    }

    /** A deterministic, content-derived key identifying this axiom (its formula). */
    private String contentKey() {
        return originalRep.toString();
    }


    @Override
    public ImmutableSet<Pair<Sort, IObserverFunction>> getUsedObservers(Services services,
            Predicate<JTerm> isCollected) {
        return DefaultImmutableSet.nil();
    }


    @Override
    public String toString() {
        return "axiom " + originalRep.toString();
    }



    /**
     * Class axioms do not have targets (in opposition to represents clauses)
     */
    @Override
    public @Nullable IObserverFunction getTarget() {
        return null;
    }

}
