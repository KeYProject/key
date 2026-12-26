/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.po.snippet;

import java.lang.reflect.InvocationTargetException;
import java.util.EnumMap;

import de.uka.ilkd.key.informationflow.ProofObligationVars;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.speclang.infflow.InformationFlowContract;

import org.key_project.logic.TermCreationException;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 *
 * @author christoph
 */
@NullMarked
class InfFlowPOSnippetFactoryImpl implements InfFlowPOSnippetFactory {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(InfFlowPOSnippetFactoryImpl.class);

    /** Collection of data important for the production of snippets. */
    final BasicSnippetData data;

    /** The first copy of the proof obligation variables. */
    final ProofObligationVars poVars1;

    /** The second copy of the proof obligation variables. */
    final ProofObligationVars poVars2;


    /**
     * Registered snippet factory methods.
     */
    private final EnumMap<Snippet, InfFlowFactoryMethod> factoryMethods =
        new EnumMap<>(Snippet.class);


    InfFlowPOSnippetFactoryImpl(InformationFlowContract contract, ProofObligationVars vars1,
            ProofObligationVars vars2, Services services) {
        this.data = new BasicSnippetData(contract, services);
        this.poVars1 = vars1.labelHeapAtPreAsAnonHeapFunc();
        this.poVars2 = vars2.labelHeapAtPreAsAnonHeapFunc();
        registerFactoryMethods(this.factoryMethods);
    }

    InfFlowPOSnippetFactoryImpl(BlockContract contract, ProofObligationVars vars1,
            ProofObligationVars vars2, @Nullable ExecutionContext context, Services services) {
        this.data = new BasicSnippetData(contract, context, services);
        this.poVars1 = vars1.labelHeapAtPreAsAnonHeapFunc();
        this.poVars2 = vars2.labelHeapAtPreAsAnonHeapFunc();
        registerFactoryMethods(this.factoryMethods);
    }

    InfFlowPOSnippetFactoryImpl(LoopSpecification invariant, ProofObligationVars vars1,
            ProofObligationVars vars2, @Nullable ExecutionContext context, JTerm guardTerm,
            Services services) {
        this.data = new BasicSnippetData(invariant, context, guardTerm, services);
        this.poVars1 = vars1.labelHeapAtPreAsAnonHeapFunc();
        this.poVars2 = vars2.labelHeapAtPreAsAnonHeapFunc();
        registerFactoryMethods(this.factoryMethods);
    }

    InfFlowPOSnippetFactoryImpl(BasicSnippetData d, ProofObligationVars vars1,
            ProofObligationVars vars2) {
        this.data = d;
        this.poVars1 = vars1.labelHeapAtPreAsAnonHeapFunc();
        this.poVars2 = vars2.labelHeapAtPreAsAnonHeapFunc();
        registerFactoryMethods(this.factoryMethods);
    }


    private static void registerFactoryMethods(
            EnumMap<Snippet, InfFlowFactoryMethod> factoryMethods) {
        try {
            for (Snippet s : Snippet.values()) {
                InfFlowFactoryMethod fm =
                    (InfFlowFactoryMethod) s.c.getDeclaredConstructor().newInstance();
                factoryMethods.put(s, fm);
            }
        } catch (InstantiationException | SecurityException | NoSuchMethodException
                | InvocationTargetException | IllegalArgumentException
                | IllegalAccessException ex) {
            LOGGER.error("Failed to register factory methods", ex);
        }
    }


    @Override
    public JTerm create(Snippet snippet) throws UnsupportedOperationException {
        try {
            InfFlowFactoryMethod m = factoryMethods.get(snippet);
            if (m == null) {
                throw new UnsupportedOperationException(
                    "Unknown factory " + "method for snippet \"" + snippet.name() + ".");
            }
            return m.produce(data, poVars1, poVars2);
        } catch (TermCreationException e) {
            throw new UnsupportedOperationException("Factory method for " + "snippet \""
                + snippet.name() + "threw " + "TermCreationException: " + e.getMessage());
        }
    }
}
