/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
// This file is part of KeY - Integrated Deductive Software Design
//
// Copyright (C) 2001-2011 Universitaet Karlsruhe (TH), Germany
// Universitaet Koblenz-Landau, Germany
// Chalmers University of Technology, Sweden
// Copyright (C) 2011-2014 Karlsruhe Institute of Technology, Germany
// Technical University Darmstadt, Germany
// Chalmers University of Technology, Sweden
//
// The KeY system is protected by the GNU General
// Public License. See LICENSE.TXT for details.
//

package de.uka.ilkd.key.java.ast.declaration;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.ast.Comment;
import de.uka.ilkd.key.java.ast.Declaration;
import de.uka.ilkd.key.java.ast.JavaNonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.speclang.Contract;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/**
 * Java declaration.
 * taken from COMPOST and changed to achieve an immutable structure
 */

public abstract class JavaDeclaration extends JavaNonTerminalProgramElement implements Declaration {

    /**
     * Modifiers.
     *
     * Caches the wrapper for the modifiers. The wrapper is needed to get access
     * to the array without hurting immutability.
     */
    @NonNull
    protected final ImmutableListArray<Modifier> modArray;

    /**
     * A proof-environment-scoped owner of contracts attached to Java AST declarations. Base Java
     * AST nodes may be shared between environments (through the cached base configuration), so
     * contracts are grouped by domain and detached when the owning environment is disposed.
     */
    public static final class ContractDomain {
        private final Set<JavaDeclaration> declarations =
            Collections.newSetFromMap(new IdentityHashMap<>());

        synchronized void track(JavaDeclaration declaration) {
            declarations.add(declaration);
        }

        /**
         * Copies all contracts attached through the source domain into this domain.
         *
         * @param source the domain to copy from
         */
        public void copyFrom(ContractDomain source) {
            final List<JavaDeclaration> sourceDeclarations;
            synchronized (source) {
                sourceDeclarations = new ArrayList<>(source.declarations);
            }
            for (JavaDeclaration declaration : sourceDeclarations) {
                declaration.copyContracts(source, this);
            }
        }

        /**
         * Detaches all contracts attached through this domain from the shared AST declarations.
         */
        public void dispose() {
            final List<JavaDeclaration> toDetach;
            synchronized (this) {
                if (declarations.isEmpty()) {
                    return;
                }
                toDetach = new ArrayList<>(declarations);
                declarations.clear();
            }
            for (JavaDeclaration declaration : toDetach) {
                declaration.removeDomain(this);
            }
        }
    }

    /**
     * Contracts derived for this AST declaration, grouped by proof-environment domain.
     */
    private final Map<ContractDomain, List<Contract>> contractsByDomain = new HashMap<>();

    /**
     * Per-declaration contract id counters, keyed by domain and {@link Contract#getTypeName()}.
     */
    private final Map<ContractDomain, Map<String, Integer>> contractCountersByDomain =
        new HashMap<>();

    /**
     * Returns the contracts attached to this declaration for the given domain.
     *
     * @param domain the proof-environment domain
     * @return an immutable snapshot of the attached contracts
     */
    public synchronized List<Contract> getContracts(ContractDomain domain) {
        return List.copyOf(contractsByDomain.getOrDefault(domain, List.of()));
    }

    /**
     * Attaches a contract to this declaration for the given domain.
     *
     * @param domain the proof-environment domain
     * @param contract the contract to attach
     */
    public synchronized void addContract(ContractDomain domain, Contract contract) {
        domain.track(this);
        contractsByDomain.computeIfAbsent(domain, ignored -> new ArrayList<>()).add(contract);
    }

    /**
     * Removes a contract from this declaration for the given domain.
     *
     * @param domain the proof-environment domain
     * @param contract the contract to remove
     */
    public synchronized void removeContract(ContractDomain domain, Contract contract) {
        final List<Contract> contracts = contractsByDomain.get(domain);
        if (contracts != null) {
            contracts.remove(contract);
        }
    }

    /**
     * Allocates the next contract id for the given contract type name on this declaration in the
     * given domain.
     *
     * @param domain the proof-environment domain
     * @param typeName the contract type name
     * @return the next free id
     */
    public synchronized int nextContractId(ContractDomain domain, String typeName) {
        domain.track(this);
        final Map<String, Integer> counters =
            contractCountersByDomain.computeIfAbsent(domain, ignored -> new HashMap<>());
        final int nextId = counters.getOrDefault(typeName, 0);
        counters.put(typeName, nextId + 1);
        return nextId;
    }

    private synchronized void copyContracts(ContractDomain source, ContractDomain target) {
        final List<Contract> sourceContracts = contractsByDomain.get(source);
        if (sourceContracts != null && !sourceContracts.isEmpty()) {
            contractsByDomain.put(target, new ArrayList<>(sourceContracts));
            target.track(this);
        }
        final Map<String, Integer> sourceCounters = contractCountersByDomain.get(source);
        if (sourceCounters != null && !sourceCounters.isEmpty()) {
            contractCountersByDomain.put(target, new HashMap<>(sourceCounters));
            target.track(this);
        }
    }

    private synchronized void removeDomain(ContractDomain domain) {
        contractsByDomain.remove(domain);
        contractCountersByDomain.remove(domain);
    }

    public JavaDeclaration(PositionInfo pi, List<Comment> comments,
            @NonNull ImmutableList<Modifier> modArray) {
        super(pi, comments);
        this.modArray = ImmutableList.asArray(modArray);
    }

    /**
     * Java declaration.
     */
    public JavaDeclaration() {
        this(null, null, ImmutableList.of());
    }


    public JavaDeclaration(Modifier[] mods) {
        this(null, null, ImmutableList.of(mods));
    }


    public JavaDeclaration(ImmutableList<Modifier> mods) {
        this(null, null, mods);
    }


    /**
     * Constructor for the transformation of COMPOST ASTs to KeY.
     *
     * @param children
     *        the children of this AST element as KeY classes. May
     *        include: several Modifier (taken as modifiers of the declaration),
     *        a Comment
     */
    public JavaDeclaration(ExtList children) {
        super(children);
        modArray = ImmutableList.asArray(children.collect(Modifier.class));
    }


    /**
     * Returns a Public, Protected, or Private Modifier, if there
     * is one, null otherwise. A return value of null can usually be
     * interpreted as package visibility.
     */
    public @Nullable Modifier getModifier() {
        for (int i = modArray.size() - 1; i >= 0; i -= 1) {
            Modifier m = modArray.get(i);
            var k = m.getKind();
            if (k.isVisibility()) {
                return m;
            }
        }
        return null;
    }

    @Override
    public @NonNull ImmutableList<Modifier> getModifiers() {
        return modArray;
    }


    public boolean containsModifier(ModifierKind type) {
        int s = modArray.size();
        for (int i = 0; i < s; i += 1) {
            if (type == modArray.get(i).getKind()) {
                return true;
            }
        }
        return false;
    }


    /**
     * Test whether the declaration is abstract.
     */
    protected boolean isAbstract() {
        return containsModifier(ModifierKind.ABSTRACT);
    }


    /**
     * Test whether the declaration is private.
     */
    protected boolean isPrivate() {
        return containsModifier(ModifierKind.PRIVATE);
    }


    /**
     * Test whether the declaration is protected.
     */
    protected boolean isProtected() {
        return containsModifier(ModifierKind.PROTECTED);
    }


    /**
     * Test whether the declaration is public.
     */
    protected boolean isPublic() {
        return containsModifier(ModifierKind.PUBLIC);
    }


    /**
     * Test whether the declaration is static.
     */
    protected boolean isStatic() {
        return containsModifier(ModifierKind.STATIC);
    }


    /**
     * Test whether the declaration is transient.
     */
    protected boolean isTransient() {
        return containsModifier(ModifierKind.TRANSIENT);
    }


    /**
     * Test whether the declaration is model (the jml modifier is meant).
     */
    protected boolean isModel() {
        return containsModifier(ModifierKind.JML_MODEL);
    }

    /**
     * Get the state count of the declaration
     */
    protected int getStateCount() {
        if (containsModifier(ModifierKind.JML_TWO_STATE)) {
            return 2;
        }
        if (containsModifier(ModifierKind.JML_NO_STATE)) {
            return 0;
        }
        return 1;
    }

    /**
     * Test whether the declaration is ghost (the jml modifier is meant).
     */
    protected boolean isGhost() {
        return containsModifier(ModifierKind.JML_GHOST);
    }


    /**
     * Test whether the declaration is volatile.
     */
    protected boolean isVolatile() {
        return containsModifier(ModifierKind.VOLATILE);
    }


    /**
     * Test whether the declaration is strictfp.
     */
    protected boolean isStrictFp() {
        return containsModifier(ModifierKind.STRICTFP);
    }


    /**
     * Test whether the declaration is final.
     */
    protected boolean isFinal() {
        return containsModifier(ModifierKind.FINAL);
    }


    /**
     * Test whether the declaration is native.
     */
    protected boolean isNative() {
        return containsModifier(ModifierKind.NATIVE);
    }


    /**
     * Test whether the declaration is synchronized.
     */
    protected boolean isSynchronized() {
        return containsModifier(ModifierKind.SYNCHRONIZED);
    }
}
