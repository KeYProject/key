/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.java.ast.NonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.declaration.JavaDeclaration;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.MergePointStatement;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.JmlStatementSpec;
import de.uka.ilkd.key.speclang.LoopContract;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.speclang.MergeContract;

import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.Nullable;

/**
 * Environment-scoped storage for translated specifications attached to Java AST nodes.
 * <p>
 * The Java AST is an immutable, shareable structure: the same AST nodes are used by proof
 * environments with different {@link Services}. Specifications contain terms and program
 * variables that belong to one environment, so they cannot be stored on the AST nodes
 * themselves. This store is owned by a {@link JavaService} and copied together with its mapping
 * when a new proof environment is created.
 */
public final class SpecificationStore {

    private final Map<JavaDeclaration, List<Contract>> contracts = new IdentityHashMap<>();
    private final Map<JavaDeclaration, Map<String, Integer>> contractCounters =
        new IdentityHashMap<>();
    private final Map<LoopStatement, LoopSpecification> loopInvariants = new IdentityHashMap<>();
    private final Map<LoopStatement, LoopSpecification> expandedLoopInvariants =
        new IdentityHashMap<>();
    private final Map<StatementBlock, ImmutableSet<BlockContract>> blockContracts =
        new IdentityHashMap<>();
    private final Map<StatementBlock, ImmutableSet<LoopContract>> loopContractsOnBlocks =
        new IdentityHashMap<>();
    private final Map<LoopStatement, ImmutableSet<LoopContract>> loopContractsOnLoops =
        new IdentityHashMap<>();
    private final Map<MergePointStatement, ImmutableSet<MergeContract>> mergeContracts =
        new IdentityHashMap<>();
    private final Map<Statement, JmlStatementSpec> statementSpecs = new IdentityHashMap<>();

    /**
     * Creates an empty store.
     */
    public SpecificationStore() {
    }

    private SpecificationStore(SpecificationStore source) {
        source.contracts.forEach(
            (decl, list) -> contracts.put(decl, new ArrayList<>(list)));
        source.contractCounters.forEach(
            (decl, ids) -> contractCounters.put(decl, new HashMap<>(ids)));
        loopInvariants.putAll(source.loopInvariants);
        expandedLoopInvariants.putAll(source.expandedLoopInvariants);
        blockContracts.putAll(source.blockContracts);
        loopContractsOnBlocks.putAll(source.loopContractsOnBlocks);
        loopContractsOnLoops.putAll(source.loopContractsOnLoops);
        mergeContracts.putAll(source.mergeContracts);
        statementSpecs.putAll(source.statementSpecs);
    }

    /**
     * Returns a copy of this store with the same specifications. The AST nodes referenced as keys
     * are shared with the source store.
     *
     * @return a copy of this store
     */
    public synchronized SpecificationStore copy() {
        return new SpecificationStore(this);
    }

    /**
     * Replaces the contents of this store with the contents of the given store. The AST nodes
     * referenced as keys are shared with the source store.
     *
     * @param source the store to copy from
     */
    public void copyFrom(SpecificationStore source) {
        if (source == this) {
            return;
        }
        synchronized (source) {
            synchronized (this) {
                contracts.clear();
                source.contracts.forEach(
                    (decl, list) -> contracts.put(decl, new ArrayList<>(list)));
                contractCounters.clear();
                source.contractCounters.forEach(
                    (decl, ids) -> contractCounters.put(decl, new HashMap<>(ids)));
                loopInvariants.clear();
                loopInvariants.putAll(source.loopInvariants);
                expandedLoopInvariants.clear();
                expandedLoopInvariants.putAll(source.expandedLoopInvariants);
                blockContracts.clear();
                blockContracts.putAll(source.blockContracts);
                loopContractsOnBlocks.clear();
                loopContractsOnBlocks.putAll(source.loopContractsOnBlocks);
                loopContractsOnLoops.clear();
                loopContractsOnLoops.putAll(source.loopContractsOnLoops);
                mergeContracts.clear();
                mergeContracts.putAll(source.mergeContracts);
                statementSpecs.clear();
                statementSpecs.putAll(source.statementSpecs);
            }
        }
    }

    // -------------------------------------------------------------------------
    // contracts on Java declarations
    // -------------------------------------------------------------------------

    /**
     * Returns an immutable snapshot of the contracts attached to the given declaration.
     *
     * @param declaration the declaration
     * @return the attached contracts
     */
    public synchronized List<Contract> getContracts(JavaDeclaration declaration) {
        return List.copyOf(contracts.getOrDefault(declaration, List.of()));
    }

    /**
     * Attaches a contract to the given declaration.
     *
     * @param declaration the declaration
     * @param contract the contract
     */
    public synchronized void addContract(JavaDeclaration declaration, Contract contract) {
        contracts.computeIfAbsent(declaration, ignored -> new ArrayList<>()).add(contract);
    }

    /**
     * Removes a contract from the given declaration.
     *
     * @param declaration the declaration
     * @param contract the contract
     */
    public synchronized void removeContract(JavaDeclaration declaration, Contract contract) {
        final List<Contract> attached = contracts.get(declaration);
        if (attached != null) {
            attached.remove(contract);
        }
    }

    /**
     * Allocates the next contract id for the given contract type name on a declaration.
     *
     * @param declaration the declaration
     * @param typeName the contract type name
     * @return the next free id
     */
    public synchronized int nextContractId(JavaDeclaration declaration, String typeName) {
        return contractCounters.computeIfAbsent(declaration, ignored -> new HashMap<>())
                .merge(typeName, 1, Integer::sum) - 1;
    }

    // -------------------------------------------------------------------------
    // loop invariants
    // -------------------------------------------------------------------------

    /**
     * Returns the loop invariant attached to the given loop, or {@code null} if none.
     *
     * @param loop the loop
     * @return the loop invariant or {@code null}
     */
    public synchronized @Nullable LoopSpecification getLoopInvariant(LoopStatement loop) {
        return loopInvariants.get(loop);
    }

    /**
     * Returns the loop invariant for the given loop. If the loop itself carries no invariant (as
     * is the case for loop nodes freshly created by substituting rule pattern templates), the
     * method searches the given program for a structurally equal loop that carries an invariant.
     *
     * @param loop the loop
     * @param program the program to search, typically the program of the goal the loop occurs in;
     *        a {@code null} value disables the search
     * @return the loop invariant, or {@code null} if none was found
     */
    public @Nullable LoopSpecification getLoopInvariant(LoopStatement loop,
            @Nullable Statement program) {
        final LoopSpecification attached = getLoopInvariant(loop);
        if (attached != null) {
            return attached;
        }
        if (program instanceof NonTerminalProgramElement nonTerminalProgram) {
            return findLoopInvariant(nonTerminalProgram, loop);
        }
        return null;
    }

    private @Nullable LoopSpecification findLoopInvariant(NonTerminalProgramElement element,
            LoopStatement target) {
        if (element instanceof LoopStatement loop && loopInvariants.get(loop) != null
                && loop.equals(target)) {
            return loopInvariants.get(loop);
        }
        for (int i = 0, childCount = element.getChildCount(); i < childCount; i++) {
            if (element.getChildAt(i) instanceof NonTerminalProgramElement child) {
                final LoopSpecification spec = findLoopInvariant(child, target);
                if (spec != null) {
                    return spec;
                }
            }
        }
        return null;
    }

    /**
     * Attaches the given loop invariant to the loop, replacing any previous one.
     *
     * @param loop the loop
     * @param invariant the invariant or {@code null}
     */
    public synchronized void setLoopInvariant(LoopStatement loop,
            @Nullable LoopSpecification invariant) {
        if (invariant == null) {
            loopInvariants.remove(loop);
        } else {
            loopInvariants.put(loop, invariant);
        }
    }

    /**
     * Copies the invariant attached to {@code from} onto {@code to}, re-binding it to {@code to}.
     * Does nothing if {@code from} carries no invariant.
     *
     * @param from the source loop
     * @param to the target loop
     */
    public void copyLoopInvariantTo(LoopStatement from, LoopStatement to) {
        final LoopSpecification inv = getLoopInvariant(from);
        if (inv != null) {
            setLoopInvariant(to, inv.setLoop(to));
        }
    }

    /**
     * Returns the loop specification produced by the last method-body expansion of the loop.
     *
     * @param loop the loop
     * @return the expanded invariant or {@code null}
     */
    public synchronized @Nullable LoopSpecification getExpandedLoopInvariant(LoopStatement loop) {
        return expandedLoopInvariants.get(loop);
    }

    /**
     * Remembers the loop specification produced by a method-body expansion of the loop.
     *
     * @param loop the loop
     * @param invariant the expanded invariant or {@code null}
     */
    public synchronized void setExpandedLoopInvariant(LoopStatement loop,
            @Nullable LoopSpecification invariant) {
        if (invariant == null) {
            expandedLoopInvariants.remove(loop);
        } else {
            expandedLoopInvariants.put(loop, invariant);
        }
    }

    // -------------------------------------------------------------------------
    // block and loop contracts
    // -------------------------------------------------------------------------

    /**
     * Returns the block contracts applying to the given block.
     *
     * @param block the block
     * @return the block contracts
     */
    public synchronized ImmutableSet<BlockContract> getBlockContracts(StatementBlock block) {
        return blockContracts.getOrDefault(block, DefaultImmutableSet.nil());
    }

    /**
     * Replaces the block contracts attaching to the given block.
     *
     * @param block the block
     * @param newContracts the contracts
     */
    public synchronized void setBlockContracts(StatementBlock block,
            @Nullable ImmutableSet<BlockContract> newContracts) {
        if (newContracts == null || newContracts.isEmpty()) {
            blockContracts.remove(block);
        } else {
            blockContracts.put(block, newContracts);
        }
    }

    /**
     * Registers a block contract on the given block.
     *
     * @param block the block
     * @param contract the contract
     */
    public synchronized void addBlockContract(StatementBlock block, BlockContract contract) {
        blockContracts.put(block, getBlockContracts(block).add(contract));
    }

    /**
     * Removes a block contract from the given block.
     *
     * @param block the block
     * @param contract the contract
     */
    public synchronized void removeBlockContract(StatementBlock block, BlockContract contract) {
        final ImmutableSet<BlockContract> remaining = getBlockContracts(block).remove(contract);
        setBlockContracts(block, remaining);
    }

    /**
     * Returns the loop contracts applying to the given block.
     *
     * @param block the block
     * @return the loop contracts
     */
    public synchronized ImmutableSet<LoopContract> getLoopContracts(StatementBlock block) {
        return loopContractsOnBlocks.getOrDefault(block, DefaultImmutableSet.nil());
    }

    /**
     * Replaces the loop contracts attaching to the given block.
     *
     * @param block the block
     * @param newContracts the contracts
     */
    public synchronized void setLoopContracts(StatementBlock block,
            @Nullable ImmutableSet<LoopContract> newContracts) {
        if (newContracts == null || newContracts.isEmpty()) {
            loopContractsOnBlocks.remove(block);
        } else {
            loopContractsOnBlocks.put(block, newContracts);
        }
    }

    /**
     * Registers a loop contract on the given block.
     *
     * @param block the block
     * @param contract the contract
     */
    public synchronized void addLoopContract(StatementBlock block, LoopContract contract) {
        loopContractsOnBlocks.put(block, getLoopContracts(block).add(contract));
    }

    /**
     * Removes a loop contract from the given block.
     *
     * @param block the block
     * @param contract the contract
     */
    public synchronized void removeLoopContract(StatementBlock block, LoopContract contract) {
        final ImmutableSet<LoopContract> remaining = getLoopContracts(block).remove(contract);
        setLoopContracts(block, remaining);
    }

    /**
     * Returns the loop contracts applying to the given loop itself.
     *
     * @param loop the loop
     * @return the loop contracts
     */
    public synchronized ImmutableSet<LoopContract> getLoopContracts(LoopStatement loop) {
        return loopContractsOnLoops.getOrDefault(loop, DefaultImmutableSet.nil());
    }

    /**
     * Replaces the loop contracts attaching to the given loop itself.
     *
     * @param loop the loop
     * @param newContracts the contracts
     */
    public synchronized void setLoopContracts(LoopStatement loop,
            @Nullable ImmutableSet<LoopContract> newContracts) {
        if (newContracts == null || newContracts.isEmpty()) {
            loopContractsOnLoops.remove(loop);
        } else {
            loopContractsOnLoops.put(loop, newContracts);
        }
    }

    /**
     * Registers a loop contract on the given loop itself.
     *
     * @param loop the loop
     * @param contract the contract
     */
    public synchronized void addLoopContract(LoopStatement loop, LoopContract contract) {
        loopContractsOnLoops.put(loop, getLoopContracts(loop).add(contract));
    }

    /**
     * Removes a loop contract from the given loop itself.
     *
     * @param loop the loop
     * @param contract the contract
     */
    public synchronized void removeLoopContract(LoopStatement loop, LoopContract contract) {
        final ImmutableSet<LoopContract> remaining = getLoopContracts(loop).remove(contract);
        setLoopContracts(loop, remaining);
    }

    // -------------------------------------------------------------------------
    // merge contracts
    // -------------------------------------------------------------------------

    /**
     * Returns the merge contracts belonging to the given merge point.
     *
     * @param mps the merge point
     * @return the merge contracts
     */
    public synchronized ImmutableSet<MergeContract> getMergeContracts(MergePointStatement mps) {
        return mergeContracts.getOrDefault(mps, DefaultImmutableSet.nil());
    }

    /**
     * Replaces the merge contracts registered on the given merge point atomically.
     *
     * @param mps the merge point
     * @param newContracts the contracts
     */
    public synchronized void setMergeContracts(MergePointStatement mps,
            @Nullable ImmutableSet<MergeContract> newContracts) {
        if (newContracts == null || newContracts.isEmpty()) {
            mergeContracts.remove(mps);
        } else {
            mergeContracts.put(mps, newContracts);
        }
    }

    /**
     * Registers a merge contract on the given merge point.
     *
     * @param mps the merge point
     * @param contract the contract
     */
    public synchronized void addMergeContract(MergePointStatement mps, MergeContract contract) {
        mergeContracts.put(mps, getMergeContracts(mps).add(contract));
    }

    /**
     * Deletes all merge contracts registered on the given merge point.
     *
     * @param mps the merge point
     */
    public synchronized void removeMergeContracts(MergePointStatement mps) {
        mergeContracts.remove(mps);
    }

    // -------------------------------------------------------------------------
    // JML statement specs
    // -------------------------------------------------------------------------

    /**
     * Returns the translated specification of the given JML statement, or {@code null} if not
     * translated yet.
     *
     * @param statement the statement
     * @return the translated specification or {@code null}
     */
    public synchronized @Nullable JmlStatementSpec getStatementSpec(Statement statement) {
        return statementSpecs.get(statement);
    }

    /**
     * Attaches the translated specification to the given JML statement.
     *
     * @param statement the statement
     * @param spec the translated specification
     */
    public synchronized void setStatementSpec(Statement statement,
            @Nullable JmlStatementSpec spec) {
        if (spec == null) {
            statementSpecs.remove(statement);
        } else {
            statementSpecs.put(statement, spec);
        }
    }
}
