/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Objects;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.proof.OpReplacer;
import de.uka.ilkd.key.speclang.Contract.OriginalVariables;
import de.uka.ilkd.key.util.InfFlowSpec;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.java.MapUtil;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Standard implementation of the LoopInvariant interface.
 */
@NullMarked
public final class LoopSpecImpl implements LoopSpecification {

    private final LoopStatement loop;
    private final @Nullable IProgramMethod pm;
    private final KeYJavaType kjt;
    /**
     * The original invariant terms for each heap.
     */
    private final Map<LocationVariable, JTerm> originalInvariants;
    /**
     * The original free invariant terms for each heap.
     */
    private final Map<LocationVariable, JTerm> originalFreeInvariants;
    /**
     * The original modifiable terms for each heap.
     */
    private final Map<LocationVariable, JTerm> originalModifiable;
    /**
     * The original free modifiable terms for each heap.
     */
    private final Map<LocationVariable, JTerm> originalFreeModifiable;
    /**
     * The original information flow specification element lists for each heap.
     */
    private final Map<LocationVariable, ImmutableList<InfFlowSpec>> originalInfFlowSpecs;
    private final @Nullable JTerm originalVariant;
    private final @Nullable JTerm originalSelfTerm;
    private final @Nullable ImmutableList<JTerm> localIns;
    private final @Nullable ImmutableList<JTerm> localOuts;
    /**
     * The mapping of the pre-heaps.
     */
    private final Map<LocationVariable, JTerm> originalAtPres;

    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------

    /**
     * Creates a loop invariant.
     *
     * @param loop the loop to which the invariant belongs.
     * @param pm the method containing the loop.
     * @param kjt the type of the class containing the method.
     * @param invariants the invariant formula for each heap.
     * @param freeInvariants the free invariant formula for each heap.
     * @param modifiable the modifiable clause for each heap.
     * @param freeModifiable the free modifiable clause for each heap.
     * @param infFlowSpecs low variables for information flow.
     * @param variant the variant term.
     * @param selfTerm the term used for the receiver object.
     * @param localIns the local variables read in the loop.
     * @param localOuts the local variables written in the loop.
     * @param atPres the term used for the at pre variables.
     */
    public LoopSpecImpl(LoopStatement loop, @Nullable IProgramMethod pm, KeYJavaType kjt,
            @Nullable Map<LocationVariable, JTerm> invariants,
            @Nullable Map<LocationVariable, JTerm> freeInvariants,
            @Nullable Map<LocationVariable, JTerm> modifiable,
            @Nullable Map<LocationVariable, JTerm> freeModifiable,
            @Nullable Map<LocationVariable, ImmutableList<InfFlowSpec>> infFlowSpecs,
            @Nullable JTerm variant,
            @Nullable JTerm selfTerm, @Nullable ImmutableList<JTerm> localIns,
            @Nullable ImmutableList<JTerm> localOuts,
            @Nullable Map<LocationVariable, JTerm> atPres) {
        assert loop != null;
        // assert modifiable != null;
        // assert heapAtPre != null;
        this.loop = loop;
        this.pm = pm;
        this.kjt = kjt;
        this.originalInvariants =
            invariants == null ? new LinkedHashMap<>() : invariants;
        this.originalFreeInvariants =
            freeInvariants == null ? new LinkedHashMap<>() : freeInvariants;
        this.originalVariant = variant;
        this.originalModifiable =
            modifiable == null ? new LinkedHashMap<>() : modifiable;
        this.originalFreeModifiable =
            freeModifiable == null ? new LinkedHashMap<>() : freeModifiable;
        this.originalInfFlowSpecs =
            infFlowSpecs == null ? new LinkedHashMap<>()
                    : infFlowSpecs;
        this.originalSelfTerm = selfTerm;
        this.localIns = localIns;
        this.localOuts = localOuts;
        this.originalAtPres = atPres == null ? new LinkedHashMap<>() : atPres;
    }

    /**
     * Creates an empty, default loop invariant for the passed loop.
     *
     * @param loop the loop to which the invariant belongs.
     * @param pm the method containing the loop.
     * @param kjt the type of the class containing the method.
     * @param selfTerm the term used for the receiver object.
     * @param atPres the term used for the at pre variables.
     */
    public LoopSpecImpl(LoopStatement loop, IProgramMethod pm, KeYJavaType kjt, JTerm selfTerm,
            Map<LocationVariable, JTerm> atPres) {
        this(loop, pm, kjt, null, null, null, null, null, null, selfTerm, null, null, atPres);
    }

    // -------------------------------------------------------------------------
    // internal methods
    // -------------------------------------------------------------------------

    private Map /* Operator, Operator, Term -> Term */<JTerm, JTerm> getReplaceMap(
            @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres) {
        final Map<JTerm, JTerm> result = new LinkedHashMap<>();

        // self
        if (selfTerm != null) {
            // assert selfTerm.sort().extendsTrans(originalSelfTerm.sort()) :
            // "instantiating sort " + originalSelfTerm.sort()
            // + " with sort " + selfTerm.sort()
            // + " which is not a subsort!";
            result.put(Objects.requireNonNull(originalSelfTerm,
                "a loop specification with a self term has a self variable"), selfTerm);
        }

        // -parameters and other local variables are always kept up to
        // date by the ProgVarReplaceVisitor

        if (atPres != null) {
            for (Map.Entry<LocationVariable, JTerm> en : originalAtPres.entrySet()) {
                LocationVariable var = en.getKey();
                JTerm replace = atPres.get(var);
                JTerm origReplace = en.getValue();
                if (replace != null && origReplace != null) {
                    assert replace.sort().equals(origReplace.sort());
                    result.put(origReplace, replace);
                }
            }
        }

        return result;
    }

    private Map<JTerm, JTerm> getInverseReplaceMap(@Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres,
            Services services) {
        final Map<JTerm, JTerm> result = new LinkedHashMap<>();
        final Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        for (Map.Entry<JTerm, JTerm> next : replaceMap.entrySet()) {
            result.put(next.getValue(), next.getKey());
        }
        return result;
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    @Override
    public LoopSpecification map(UnaryOperator<JTerm> op, Services services) {
        Map<LocationVariable, JTerm> newInvariants = originalInvariants.entrySet().stream()
                .collect(MapUtil.collector(Map.Entry::getKey, entry -> op.apply(entry.getValue())));
        Map<LocationVariable, JTerm> newFreeInvariants = originalFreeInvariants.entrySet().stream()
                .collect(MapUtil.collector(Map.Entry::getKey, entry -> op.apply(entry.getValue())));
        Map<LocationVariable, JTerm> newModifiable = originalModifiable.entrySet().stream()
                .collect(MapUtil.collector(Map.Entry::getKey, entry -> op.apply(entry.getValue())));
        Map<LocationVariable, JTerm> newFreeModifiable =
            originalFreeModifiable.entrySet().stream().collect(
                MapUtil.collector(Map.Entry::getKey, entry -> op.apply(entry.getValue())));
        Map<LocationVariable, ImmutableList<InfFlowSpec>> newInfFlowSpecs =
            originalInfFlowSpecs.entrySet().stream()
                    .collect(MapUtil.collector(Map.Entry::getKey, entry -> entry.getValue().stream()
                            .map(spec -> spec.map(op)).collect(ImmutableList.collector())));
        JTerm newVariant = originalVariant == null ? null : op.apply(originalVariant);
        JTerm newSelfTerm = originalSelfTerm == null ? null : op.apply(originalSelfTerm);
        ImmutableList<JTerm> newLocalIns =
            Objects.requireNonNull(localIns, "local ins").stream().map(op)
                    .collect(ImmutableList.collector());
        ImmutableList<JTerm> newLocalOuts =
            Objects.requireNonNull(localOuts, "local outs").stream().map(op)
                    .collect(ImmutableList.collector());
        Map<LocationVariable, JTerm> newAtPres = originalAtPres.entrySet().stream()
                .collect(MapUtil.collector(Map.Entry::getKey, entry -> op.apply(entry.getValue())));

        return new LoopSpecImpl(loop, pm, kjt, newInvariants, newFreeInvariants, newModifiable,
            newFreeModifiable, newInfFlowSpecs, newVariant, newSelfTerm, newLocalIns, newLocalOuts,
            newAtPres);
    }

    @Override
    public LoopStatement getLoop() {
        return loop;
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // a loop may have no clause on a
                                                                  // specific heap; absence is
    // encoded as null, but LoopSpecification declares these getters
    // @NonNull (should be widened to @Nullable)
    public JTerm getInvariant(LocationVariable heap, @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres, Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        return or.replace(originalInvariants.get(heap));
    }

    @Override
    @SuppressWarnings({ "NullAway", "dereference.of.nullable", "return.type.incompatible" }) // see
                                                                                             // getInvariant(LocationVariable,
                                                                                             // JTerm,
                                                                                             // Map,
                                                                                             // Services)
    public JTerm getInvariant(Services services) {
        return originalInvariants.get(services.getTypeConverter().getHeapLDT().getHeap());
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // see
                                                                  // getInvariant(LocationVariable,
                                                                  // JTerm, Map, Services)
    public JTerm getFreeInvariant(LocationVariable heap, @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres, Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        return or.replace(originalFreeInvariants.get(heap));
    }

    @Override
    @SuppressWarnings({ "NullAway", "dereference.of.nullable", "return.type.incompatible" }) // see
                                                                                             // getInvariant(LocationVariable,
                                                                                             // JTerm,
                                                                                             // Map,
                                                                                             // Services)
    public JTerm getFreeInvariant(Services services) {
        return originalFreeInvariants.get(services.getTypeConverter().getHeapLDT().getHeap());
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // see
                                                                  // getInvariant(LocationVariable,
                                                                  // JTerm, Map, Services)
    public JTerm getModifiable(LocationVariable heap, @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres, Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        return or.replace(originalModifiable.get(heap));
    }

    @Override
    @SuppressWarnings({ "NullAway", "dereference.of.nullable", "return.type.incompatible" }) // see
                                                                                             // getInvariant(LocationVariable,
                                                                                             // JTerm,
                                                                                             // Map,
                                                                                             // Services)
    public JTerm getModifiable(@Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres,
            Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        LocationVariable baseHeap = services.getTypeConverter().getHeapLDT().getHeap();
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        return or.replace(originalModifiable.get(baseHeap));
    }

    @Override
    public JTerm getFreeModifiable(LocationVariable heap, @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres, Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        final JTerm originalFreeModForHeap = originalFreeModifiable.get(heap);
        if (originalFreeModForHeap != null) {
            return Objects.requireNonNull(or.replace(originalFreeModForHeap),
                "free modifiable clause");
        } else {
            return services.getTermBuilder().strictlyNothing();
        }
    }

    @Override
    public ImmutableList<InfFlowSpec> getInfFlowSpecs(LocationVariable heap,
            @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres, Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        return or.replaceInfFlowSpec(originalInfFlowSpecs.get(heap));
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // a loop may have no info flow
                                                                  // specs on a heap (no entry in
                                                                  // the
    // map, hence null), but the interface declares @NonNull
    public ImmutableList<InfFlowSpec> getInfFlowSpecs(LocationVariable heap) {
        return originalInfFlowSpecs.get(heap);
    }

    @Override
    public ImmutableList<InfFlowSpec> getInfFlowSpecs(Services services) {
        LocationVariable baseHeap =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT").getHeap();
        return getInfFlowSpecs(baseHeap);
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // the variant may be absent (no
                                                                  // decreases clause, hence null),
    // but LoopSpecification.getVariant declares @NonNull
    public JTerm getVariant(@Nullable JTerm selfTerm, @Nullable Map<LocationVariable, JTerm> atPres,
            Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> replaceMap = getReplaceMap(selfTerm, atPres);
        OpReplacer or = new OpReplacer(replaceMap, services.getTermFactory(), services.getProof());
        return or.replace(originalVariant);
    }

    @Override
    public Map<LocationVariable, JTerm> getInternalInvariants() {
        return originalInvariants;
    }

    @Override
    public Map<LocationVariable, JTerm> getInternalFreeInvariants() {
        return originalFreeInvariants;
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // see getVariant(JTerm, Map,
                                                                  // Services)
    public JTerm getInternalVariant() {
        return originalVariant;
    }

    @Override
    public Map<LocationVariable, JTerm> getInternalModifiable() {
        return originalModifiable;
    }

    @Override
    public Map<LocationVariable, JTerm> getInternalFreeModifiable() {
        return originalFreeModifiable;
    }

    @Override
    public Map<LocationVariable, ImmutableList<InfFlowSpec>> getInternalInfFlowSpec() {
        return originalInfFlowSpecs;
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // static loops have no self term
                                                                  // (null), but the interface
    // declares JTerm getInternalSelfTerm() as @NonNull
    public JTerm getInternalSelfTerm() {
        return originalSelfTerm;
    }

    @Override
    public JTerm getModifiable() {
        return originalModifiable.values().iterator().next();
    }

    @Override
    public Map<LocationVariable, JTerm> getInternalAtPres() {
        // for(LocationVariable h : originalAtPres.keySet()) {
        // result.put(h, originalAtPres.get(h));
        // }
        Map<LocationVariable, JTerm> result = new LinkedHashMap<>(originalAtPres);
        return result;
    }

    @Override
    public LoopSpecification create(LoopStatement loop, IProgramMethod pm, KeYJavaType kjt,
            Map<LocationVariable, JTerm> invariants, Map<LocationVariable, JTerm> freeInvariants,
            Map<LocationVariable, JTerm> modifiable,
            Map<LocationVariable, JTerm> freeModifiable,
            Map<LocationVariable, ImmutableList<InfFlowSpec>> infFlowSpecs, @Nullable JTerm variant,
            @Nullable JTerm selfTerm, ImmutableList<JTerm> localIns, ImmutableList<JTerm> localOuts,
            Map<LocationVariable, JTerm> atPres) {
        return new LoopSpecImpl(loop, pm, kjt, invariants, freeInvariants, modifiable,
            freeModifiable, infFlowSpecs, variant, selfTerm, localIns, localOuts, atPres);
    }

    @Override
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" }) // the method context (pm) is
                                                                    // @Nullable here but the
                                                                    // delegating
    // create(loop, pm, ...) declares its pm parameter @NonNull (the
    // interface should be widened like the constructor's)
    public LoopSpecification create(LoopStatement loop, Map<LocationVariable, JTerm> invariants,
            Map<LocationVariable, JTerm> freeInvariants, Map<LocationVariable, JTerm> modifiable,
            Map<LocationVariable, JTerm> freeModifiable,
            Map<LocationVariable, ImmutableList<InfFlowSpec>> infFlowSpecs, @Nullable JTerm variant,
            @Nullable JTerm selfTerm, ImmutableList<JTerm> localIns, ImmutableList<JTerm> localOuts,
            Map<LocationVariable, JTerm> atPres) {
        return create(loop, pm, kjt, invariants, freeInvariants, modifiable, freeModifiable,
            infFlowSpecs, variant, selfTerm, localIns, localOuts, atPres);
    }

    @Override
    public LoopSpecification instantiate(Map<LocationVariable, JTerm> invariants,
            Map<LocationVariable, JTerm> freeInvariants, @Nullable JTerm variant) {
        return configurate(invariants, freeInvariants, originalModifiable, originalFreeModifiable,
            originalInfFlowSpecs, variant);
    }

    @Override
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" }) // localIns/localOuts are null
                                                                    // when absent, but create's
    // parameters are @NonNull in the interface (should be @Nullable)
    public LoopSpecification configurate(Map<LocationVariable, JTerm> invariants,
            Map<LocationVariable, JTerm> freeInvariants, Map<LocationVariable, JTerm> modifiable,
            Map<LocationVariable, JTerm> freeModifiable,
            Map<LocationVariable, ImmutableList<InfFlowSpec>> infFlowSpecs,
            @Nullable JTerm variant) {
        return create(loop, invariants, freeInvariants, modifiable, freeModifiable, infFlowSpecs,
            variant, originalSelfTerm, localIns, localOuts, originalAtPres);
    }

    @Override
    public LoopSpecification setLoop(LoopStatement loop) {
        return new LoopSpecImpl(loop, pm, kjt, originalInvariants, originalFreeInvariants,
            originalModifiable, originalFreeModifiable, originalInfFlowSpecs, originalVariant,
            originalSelfTerm, localIns, localOuts, originalAtPres);
    }

    @Override
    public LoopSpecification setTarget(IProgramMethod newPM) {
        return new LoopSpecImpl(loop, newPM, kjt, originalInvariants, originalFreeInvariants,
            originalModifiable, originalFreeModifiable, originalInfFlowSpecs, originalVariant,
            originalSelfTerm, localIns, localOuts, originalAtPres);
    }

    @Override
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    public LoopSpecification setInvariant(Map<LocationVariable, JTerm> invariants,
            Map<LocationVariable, JTerm> freeInvariants, @Nullable JTerm selfTerm,
            @Nullable Map<LocationVariable, JTerm> atPres, Services services) {
        assert (selfTerm == null) == (originalSelfTerm == null);
        Map<JTerm, JTerm> inverseReplaceMap = getInverseReplaceMap(selfTerm, atPres, services);
        OpReplacer or =
            new OpReplacer(inverseReplaceMap, services.getTermFactory(), services.getProof());

        Map<LocationVariable, JTerm> newInvariants = new LinkedHashMap<>();
        for (LocationVariable heap : invariants.keySet()) {
            newInvariants.put(heap, or.replace(invariants.get(heap)));
        }

        Map<LocationVariable, JTerm> newFreeInvariants = new LinkedHashMap<>();
        for (LocationVariable heap : freeInvariants.keySet()) {
            newFreeInvariants.put(heap, or.replace(freeInvariants.get(heap)));
        }
        return new LoopSpecImpl(loop, pm, kjt, newInvariants, newFreeInvariants, originalModifiable,
            originalFreeModifiable, originalInfFlowSpecs, originalVariant, originalSelfTerm,
            localIns, localOuts, originalAtPres);
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnLoopInvariant(this);
    }

    @Override
    public String toString() {
        return "invariants: " + originalInvariants + "free invariants: " + originalFreeInvariants
            + "; modifiable: " + originalModifiable + "; information flow specification: "
            + originalInfFlowSpecs + "; variant: " + originalVariant + "; input parameters: "
            + localIns + "; output parameters: " + localOuts;
    }

    /**
     * Return a plain text representation of this loop specification.
     *
     * @param services the services object
     * @param usePrettyPrinting determines whether we get pretty or raw text
     * @param useUnicodeSymbols determines whether unicode will be used
     * @param hidePackagePrefix
     * @return the plain text representation as a string
     */
    public String getPlainText(Services services, boolean usePrettyPrinting,
            boolean useUnicodeSymbols, boolean hidePackagePrefix) {
        final HeapLDT heapLDT =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT");
        return getPlainText(services, heapLDT.getAllHeaps(), usePrettyPrinting, useUnicodeSymbols,
            hidePackagePrefix);
    }

    @Override
    public String getPlainText(Services services, Iterable<LocationVariable> heapContext,
            boolean usePrettyPrinting, boolean useUnicodeSymbols,
            boolean hidePackagePrefix) {
        final HeapLDT heapLDT =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT");
        final LocationVariable baseHeap = heapLDT.getHeap();

        StringBuilder mods = new StringBuilder();
        for (LocationVariable h : heapContext) {
            if (originalModifiable.get(h) != null) {
                String printMods = LogicPrinter.quickPrintTerm(originalModifiable.get(h), services,
                    usePrettyPrinting, useUnicodeSymbols, hidePackagePrefix);
                mods.append("\n").append("mod").append(h == baseHeap ? "" : "[" + h + "]")
                        .append(": ").append(printMods);
            }
        }

        StringBuilder invariants = new StringBuilder();
        for (LocationVariable h : heapContext) {
            if (originalInvariants.get(h) != null) {
                String printPosts = LogicPrinter.quickPrintTerm(originalInvariants.get(h), services,
                    usePrettyPrinting, useUnicodeSymbols, hidePackagePrefix);
                invariants.append("\n").append("invariant")
                        .append(h == baseHeap ? "" : "[" + h + "]").append(": ").append(printPosts);
            }
        }

        return invariants + (originalVariant != null
                ? ";\nvariant: " + LogicPrinter.quickPrintTerm(originalVariant, services,
                    usePrettyPrinting, useUnicodeSymbols, hidePackagePrefix)
                : ";") + mods;
    }

    @Override
    public String getDisplayName() {
        return "Loop Invariant";
    }

    @Override
    public @Nullable IProgramMethod getTarget() {
        return this.pm;
    }

    @Override
    public KeYJavaType getKJT() {
        return this.kjt;
    }

    @Override
    public String getName() {
        return "Loop Invariant";
    }

    @Override
    public String getUniqueName() {
        if (pm != null) {
            return "Loop Invariant " + getLoop().getStartPosition().line() + " "
                + pm.getUniqueName();
        } else {
            return "Loop Invariant " + getLoop().getStartPosition().line() + " "
                + Math.abs(getLoop().hashCode());
        }
    }

    @Override
    public @Nullable ModifierKind getVisibility() {
        assert false;
        return null;
    }

    @Override
    public boolean hasInfFlowSpec(Services services) {
        return !getInfFlowSpecs(services).isEmpty();
    }

    @Override
    public LoopSpecification setTarget(KeYJavaType newKJT, IObserverFunction newPM) {
        assert newPM instanceof IProgramMethod;
        return new LoopSpecImpl(loop, (IProgramMethod) newPM, newKJT, originalInvariants,
            originalFreeInvariants, originalModifiable, originalFreeModifiable,
            originalInfFlowSpecs, originalVariant, originalSelfTerm, localIns,
            localOuts, originalAtPres);
    }

    @Override
    public OriginalVariables getOrigVars() {
        Map<LocationVariable, LocationVariable> atPreVars =
            new LinkedHashMap<>();
        for (LocationVariable h : originalAtPres.keySet()) {
            atPreVars.put(h, (LocationVariable) originalAtPres.get(h).op());
        }
        final LocationVariable self;
        if (this.originalSelfTerm != null
                && this.originalSelfTerm.op() instanceof ProgramVariable) {
            self = (LocationVariable) this.originalSelfTerm.op();
        } else if (this.originalSelfTerm != null) {
            self =
                new LocationVariable(new ProgramElementName(originalSelfTerm.op().toString()),
                    new TypeRef(kjt));
        } else {
            self = null;
        }
        return new OriginalVariables(self, null, null, atPreVars,
            ImmutableList.nil());
    }

}
