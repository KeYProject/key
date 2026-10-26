/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.macros;

import de.uka.ilkd.key.control.UserInterfaceControl;
import de.uka.ilkd.key.informationflow.po.BlockExecutionPO;
import de.uka.ilkd.key.informationflow.po.IFProofObligationVars;
import de.uka.ilkd.key.informationflow.proof.InfFlowProof;
import de.uka.ilkd.key.informationflow.rule.InfFlowBlockContractInternalRule.InfFlowBlockContractInternalBuiltInRuleApp;
import de.uka.ilkd.key.informationflow.rule.tacletbuilder.BlockInfFlowUnfoldTacletBuilder;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.macros.ProofMacroFinishedInfo;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.ProofOblInput;
import de.uka.ilkd.key.rule.BlockContractInternalBuiltInRuleApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.BlockContract;

import org.key_project.prover.engine.ProverTaskListener;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 *
 * @author christoph
 */
@NullMarked
public class FinishAuxiliaryBlockComputationMacro extends AbstractFinishAuxiliaryComputationMacro {

    @Override
    public boolean canApplyTo(Proof proof, ImmutableList<Goal> goals,
            @Nullable PosInOccurrence posInOcc) {
        if (proof != null && proof.getServices() != null) {
            final ProofOblInput poForProof =
                proof.getServices().getSpecificationRepository().getProofOblInput(proof);
            if (poForProof instanceof BlockExecutionPO blockPO) {
                final Goal initiatingGoal = blockPO.getInitiatingGoal();
                final Node parent = initiatingGoal.node().parent();
                if (parent != null) {
                    final RuleApp app = parent.getAppliedRuleApp();
                    return app instanceof BlockContractInternalBuiltInRuleApp;
                }
            }
        }
        return false;
    }

    @Override
    public ProofMacroFinishedInfo applyTo(UserInterfaceControl uic, final Proof proof,
            ImmutableList<Goal> goals, @Nullable PosInOccurrence posInOcc,
            @Nullable ProverTaskListener listener) {
        assert canApplyTo(proof, goals, posInOcc);

        final ProofOblInput poForProof =
            proof.getServices().getSpecificationRepository().getProofOblInput(proof);

        // must be BlockExecutionPO otherwise canApplyTo would not have been true
        // and we assume that before calling this method, the applicability of the macro was checked
        if (!(poForProof instanceof BlockExecutionPO blockPO)) {
            throw new NullPointerException(
                "No block execution proof obligation for the auxiliary proof.");
        }
        final Goal initiatingGoal = blockPO.getInitiatingGoal();
        final InfFlowProof initiatingProof = (InfFlowProof) initiatingGoal.proof();
        final Services services = initiatingProof.getServices();

        // initiating goal must not be root and it is the result of a block contract application
        // otherwise the applicable check would have already failed
        // and we assume that before calling this method, the applicability of the macro was checked
        final Node parent = initiatingGoal.node().parent();
        if (parent == null) {
            throw new NullPointerException("No parent node of the initiating goal.");
        }
        final RuleApp app = parent.getAppliedRuleApp();
        if (app == null) {
            throw new NullPointerException("No applied rule app on the parent node.");
        }
        final var blockRuleApp = (InfFlowBlockContractInternalBuiltInRuleApp) app;
        final BlockContract contract = blockRuleApp.getContract();
        if (contract == null) {
            throw new NullPointerException("No block contract for the rule application.");
        }
        IFProofObligationVars ifVars = blockRuleApp.getInformationFlowProofObligationVars();
        if (ifVars == null) {
            throw new NullPointerException("No information flow proof obligation variables for "
                + "the rule application.");
        }
        ifVars = ifVars.labelHeapAtPreAsAnonHeapFunc();

        mergeNamespaces(initiatingProof, proof);

        // create and register resulting taclets
        final JTerm result = calculateResultingTerm(proof, ifVars, initiatingGoal);
        final Taclet rwTaclet =
            buildBlockInfFlowUnfoldTaclet(services, blockRuleApp, contract, ifVars, result);

        initiatingProof.addLabeledTotalTerm(result);
        initiatingProof.addLabeledIFSymbol(rwTaclet);
        initiatingGoal.addTaclet(rwTaclet, SVInstantiations.EMPTY_SVINSTANTIATIONS, true);

        addContractApplicationTaclets(initiatingGoal, proof);
        initiatingProof.unionIFSymbols(((InfFlowProof) proof).getIFSymbols());
        initiatingProof.getIFSymbols().useProofSymbols();

        // close auxiliary computation proof
        initiatingProof.addSideProof((InfFlowProof) proof);
        proof.dispose();

        return new ProofMacroFinishedInfo(this, initiatingGoal);
    }

    /**
     * constructs a taclet to unfold block contracts for information flow reasoning
     *
     * @param services the Services
     * @param blockRuleApp the rule application of the block contract
     * @param contract the block contract
     * @param ifVars variables specific for the IF proof obligation
     * @param result the term representing the result (?) // TODO: someone who knows what the taclet
     *        does please provide a description
     * @return the created taclet
     */
    private Taclet buildBlockInfFlowUnfoldTaclet(final Services services,
            final BlockContractInternalBuiltInRuleApp<?> blockRuleApp, final BlockContract contract,
            IFProofObligationVars ifVars, final JTerm result) {
        final BlockInfFlowUnfoldTacletBuilder tacletBuilder =
            new BlockInfFlowUnfoldTacletBuilder(services);
        tacletBuilder.setContract(contract);
        tacletBuilder.setExecutionContext(blockRuleApp.getExecutionContext());
        tacletBuilder.setInfFlowVars(ifVars);
        tacletBuilder.setReplacewith(result);
        return tacletBuilder.buildTaclet();
    }
}
