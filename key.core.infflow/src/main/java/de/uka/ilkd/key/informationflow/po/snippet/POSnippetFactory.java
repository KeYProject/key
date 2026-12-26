/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.po.snippet;

import de.uka.ilkd.key.informationflow.ProofObligationVars;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.speclang.infflow.InformationFlowContract;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * @author christoph
 */
@NullMarked
public class POSnippetFactory {

    public static BasicPOSnippetFactory getBasicFactory(FunctionalOperationContract contract,
            ProofObligationVars vars, Services services) {
        return new BasicPOSnippetFactoryImpl(contract, vars, services);
    }

    public static BasicPOSnippetFactory getBasicFactory(LoopSpecification invariant,
            ProofObligationVars vars, @Nullable ExecutionContext context, JTerm guardTerm,
            Services services) {
        return new BasicPOSnippetFactoryImpl(invariant, vars, context, guardTerm, services);
    }

    public static BasicPOSnippetFactory getBasicFactory(InformationFlowContract contract,
            ProofObligationVars vars, Services services) {
        return new BasicPOSnippetFactoryImpl(contract, vars, services);
    }

    public static BasicPOSnippetFactory getBasicFactory(BlockContract contract,
            ProofObligationVars vars, @Nullable ExecutionContext context, Services services) {
        return new BasicPOSnippetFactoryImpl(contract, vars, context, services);
    }

    static BasicPOSnippetFactory getBasicFactory(BasicSnippetData data,
            ProofObligationVars poVars) {
        return new BasicPOSnippetFactoryImpl(data, poVars);
    }

    public static InfFlowPOSnippetFactory getInfFlowFactory(LoopSpecification invariant,
            ProofObligationVars vars1, ProofObligationVars vars2,
            @Nullable ExecutionContext context, JTerm guardTerm, Services services) {
        return new InfFlowPOSnippetFactoryImpl(invariant, vars1, vars2, context, guardTerm,
            services);
    }

    public static InfFlowPOSnippetFactory getInfFlowFactory(InformationFlowContract contract,
            ProofObligationVars vars1, ProofObligationVars vars2, Services services) {
        return new InfFlowPOSnippetFactoryImpl(contract, vars1, vars2, services);
    }

    public static InfFlowPOSnippetFactory getInfFlowFactory(BlockContract contract,
            ProofObligationVars vars1, ProofObligationVars vars2,
            @Nullable ExecutionContext context, Services services) {
        return new InfFlowPOSnippetFactoryImpl(contract, vars1, vars2, context, services);
    }

    static InfFlowPOSnippetFactory getInfFlowFactory(BasicSnippetData data,
            ProofObligationVars vars1, ProofObligationVars vars2) {
        return new InfFlowPOSnippetFactoryImpl(data, vars1, vars2);
    }
}
