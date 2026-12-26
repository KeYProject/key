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
import de.uka.ilkd.key.speclang.FunctionalOperationContract;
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
class BasicPOSnippetFactoryImpl implements BasicPOSnippetFactory {
    private static final Logger LOGGER =
        LoggerFactory.getLogger(BasicPOSnippetFactoryImpl.class);

    /**
     * Collection of data important for the production of snippets.
     */
    private final BasicSnippetData data;

    /**
     * Variables belonging to the proof obligation.
     */
    private final ProofObligationVars poVars;

    /**
     * Registered snippet factory methods.
     */
    private final EnumMap<Snippet, FactoryMethod> factoryMethods =
        new EnumMap<>(Snippet.class);


    BasicPOSnippetFactoryImpl(BasicSnippetData data, ProofObligationVars poVars) {
        this.data = data;
        this.poVars = poVars;
        registerFactoryMethods(this.factoryMethods);
    }


    BasicPOSnippetFactoryImpl(FunctionalOperationContract contract, ProofObligationVars poVars,
            Services services) {
        this.data = new BasicSnippetData(contract, services);
        this.poVars = poVars;
        registerFactoryMethods(this.factoryMethods);
    }

    BasicPOSnippetFactoryImpl(LoopSpecification invariant, ProofObligationVars poVars,
            @Nullable ExecutionContext context, JTerm guardTerm, Services services) {
        this.data = new BasicSnippetData(invariant, context, guardTerm, services);
        this.poVars = poVars;
        registerFactoryMethods(this.factoryMethods);
    }


    BasicPOSnippetFactoryImpl(InformationFlowContract contract, ProofObligationVars poVars,
            Services services) {
        this.data = new BasicSnippetData(contract, services);
        this.poVars = poVars;
        registerFactoryMethods(this.factoryMethods);
    }


    BasicPOSnippetFactoryImpl(BlockContract contract, ProofObligationVars poVars,
            @Nullable ExecutionContext context, Services services) {
        this.data = new BasicSnippetData(contract, context, services);
        this.poVars = poVars;
        registerFactoryMethods(this.factoryMethods);
    }


    private static void registerFactoryMethods(
            EnumMap<Snippet, FactoryMethod> factoryMethods) {
        try {
            for (Snippet s : Snippet.values()) {
                FactoryMethod fm = (FactoryMethod) s.c.getDeclaredConstructor().newInstance();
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
            FactoryMethod m = factoryMethods.get(snippet);
            if (m == null) {
                throw new UnsupportedOperationException(
                    "Unknown factory " + "method for snippet \"" + snippet.name() + ".");
            }
            return m.produce(data, poVars);
        } catch (TermCreationException e) {
            throw new UnsupportedOperationException("Factory method for " + "snippet \""
                + snippet.name() + " threw " + "TermCreationException: " + e.getMessage(), e);
        }
    }

}
