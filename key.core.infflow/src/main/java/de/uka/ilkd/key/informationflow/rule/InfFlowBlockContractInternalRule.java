/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.rule;

import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.informationflow.ProofObligationVars;
import de.uka.ilkd.key.informationflow.po.BlockExecutionPO;
import de.uka.ilkd.key.informationflow.po.IFProofObligationVars;
import de.uka.ilkd.key.informationflow.po.SymbolicExecutionPO;
import de.uka.ilkd.key.informationflow.po.snippet.InfFlowPOSnippetFactory;
import de.uka.ilkd.key.informationflow.po.snippet.POSnippetFactory;
import de.uka.ilkd.key.informationflow.proof.InfFlowCheckInfo;
import de.uka.ilkd.key.informationflow.proof.InfFlowProof;
import de.uka.ilkd.key.informationflow.proof.init.StateVars;
import de.uka.ilkd.key.informationflow.rule.tacletbuilder.InfFlowBlockContractTacletBuilder;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.ast.statement.JavaStatement;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.label.ParameterlessTermLabel;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.proof.init.FunctionalBlockContractPO;
import de.uka.ilkd.key.rule.AuxiliaryContractBuilders.ConditionsAndClausesBuilder;
import de.uka.ilkd.key.rule.AuxiliaryContractBuilders.GoalsConfigurator;
import de.uka.ilkd.key.rule.BlockContractInternalBuiltInRuleApp;
import de.uka.ilkd.key.rule.BlockContractInternalRule;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.AuxiliaryContract;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.LogicServices;
import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static org.key_project.logic.op.Function.FunctionKind.SKOLEM;

/**
 * <p>
 * Rule for the application of {@link BlockContract}s.
 * </p>
 *
 * <p>
 * This splits the goal into two branches:
 * <ol>
 * <li>Validity</li>
 * <li>Precondition</li>
 * <li>Usage</li>
 * </ol>
 * </p>
 *
 * @see BlockContractInternalBuiltInRuleApp
 *
 * @author wacker, lanzinger
 */
@NullMarked
public class InfFlowBlockContractInternalRule extends BlockContractInternalRule {

    /**
     * The only instance of this class.
     */
    public static final InfFlowBlockContractInternalRule INSTANCE =
        new InfFlowBlockContractInternalRule();

    /**
     * This rule's name.
     */
    private static final Name NAME = new Name("InfFlow Block Contract (Internal)");

    private InfFlowBlockContractInternalRule() {
        super();
    }

    @Override
    public BlockContractInternalBuiltInRuleApp<? extends BlockContractInternalRule> createApp(
            @Nullable PosInOccurrence occurrence, LogicServices services) {
        return new InfFlowBlockContractInternalBuiltInRuleApp(this, occurrence);
    }

    /**
     *
     * @param goal the current goal.
     * @param contract the contract being applied.
     * @param heaps the heaps.
     * @param localInVariables all free program variables in the block.
     * @param anonymisationHeaps the anonymization heaps.
     * @param contextUpdate the context update.
     * @param remembranceUpdate the remembrance update.
     * @param localOutVariables all free program variables modified by the block.
     * @param configurator a configurator.
     * @param services services.
     * @return a list containing the new goals.
     */
    protected ImmutableList<Goal> splitIntoGoals(final Goal goal, final BlockContract contract,
            final List<LocationVariable> heaps,
            final ImmutableSet<LocationVariable> localInVariables,
            final Map<LocationVariable, Function> anonymisationHeaps,
            final JTerm contextUpdate,
            final JTerm remembranceUpdate, final ImmutableSet<LocationVariable> localOutVariables,
            final GoalsConfigurator configurator, final Services services) {
        return goal.split(3);
    }

    @Override
    public Name name() {
        return NAME;
    }

    /**
     * Sets up the validity goal as the first goal in the list.
     *
     * @param result the new goals.
     * @param contract the block contract being applied.
     * @param application the rule application.
     * @param instantiation the instantiation.
     * @param heaps the heaps.
     * @param anonymisationHeaps the anonymization heaps.
     * @param localInVariables all free program variables in the block.
     * @param localOutVariables all free program variables modified by the block.
     * @param variables the variables.
     * @param preconditions the preconditions.
     * @param assumptions the postconditions.
     * @param frameCondition the framing condition.
     * @param updates the updates.
     * @param configurator a Configurator.
     * @param conditionsAndClausesBuilder a ConditionsAndClausesBuilder
     * @param services services.
     */
    @Override
    protected void setUpValidityGoal(final ImmutableList<Goal> result,
            final BlockContract contract, final BlockContractInternalBuiltInRuleApp<?> application,
            final Instantiation instantiation, final List<LocationVariable> heaps,
            final Map<LocationVariable, Function> anonymisationHeaps,
            final ImmutableSet<LocationVariable> localInVariables,
            final ImmutableSet<LocationVariable> localOutVariables,
            final BlockContract.Variables variables, final JTerm[] preconditions,
            final JTerm[] assumptions, final JTerm frameCondition, final JTerm[] updates,
            final GoalsConfigurator configurator,
            final ConditionsAndClausesBuilder conditionsAndClausesBuilder,
            final Services services) {
        Goal validityGoal = result.tail().tail().head();
        assert validityGoal != null;
        var app = (InfFlowBlockContractInternalBuiltInRuleApp) application;

        final ProgramVariable exceptionParameter;
        final TypeReference exceptionType = variables.exception.getTypeReference();
        if (exceptionType == null) {
            throw new NullPointerException(
                "No type for the exception parameter variable " + variables.exception + ".");
        }
        exceptionParameter = createLocalVariable("e", exceptionType, services);
        validityGoal.setBranchLabel("Information Flow Validity");

        // clear goal
        validityGoal.node().setSequent(JavaDLSequentKit.getInstance().getEmptySequent());
        validityGoal.clearAndDetachRuleAppIndex();
        final TermBuilder tb = services.getTermBuilder();

        if (contract.hasModifiableClause(heaps.getFirst()) && contract.hasInfFlowSpecs()) {
            // set up information flow validity goal
            InfFlowValidityData infFlowValidityData = setUpInfFlowValidityGoal(validityGoal,
                contract, anonymisationHeaps, services, variables, exceptionParameter, heaps,
                localInVariables, localOutVariables, app, instantiation);
            // do additional inf flow preparations on the usage goal
            setUpInfFlowPartOfUsageGoal(Objects.requireNonNull(result.head()),
                infFlowValidityData,
                updates[0],
                updates[1],
                updates[2], tb);
        } else {
            // nothing to prove -> set up trivial goal
            validityGoal.addFormula(new SequentFormula(tb.tt()), false, true);
        }
    }

    protected InfFlowValidityData setUpInfFlowValidityGoal(final Goal infFlowGoal,
            final BlockContract contract,
            final Map<LocationVariable, Function> anonymisationHeaps,
            final Services services, final AuxiliaryContract.Variables variables,
            final ProgramVariable exceptionParameter, final List<LocationVariable> heaps,
            final ImmutableSet<LocationVariable> localInVariables,
            final ImmutableSet<LocationVariable> localOutVariables,
            final InfFlowBlockContractInternalBuiltInRuleApp application,
            final Instantiation instantiation) {
        assert heaps.size() == 1 && anonymisationHeaps.size() <= 1
                : "information flow extension is at the moment not "
                    + "compatible with the non-base-heap setting";
        // prepare information flow analysis
        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();
        if (heapLDT == null) {
            throw new NullPointerException(
                "No heap type defined in the services type converter.");
        }
        final LocationVariable baseHeap = heapLDT.getHeap();
        final TermBuilder tb = services.getTermBuilder();
        assert infFlowGoal.proof() instanceof InfFlowProof;
        final InfFlowProof proof = (InfFlowProof) infFlowGoal.proof();

        final ImmutableList<JTerm> localIns = toTermList(localInVariables, tb);
        final ImmutableList<JTerm> localOuts = toTermList(localOutVariables, tb);
        final ImmutableList<JTerm> localOutsAtPre = buildLocalOutsAtPre(localOuts, services);
        final ImmutableList<JTerm> localOutsAtPost = buildLocalOutsAtPost(localOuts, services);
        final ImmutableList<JTerm> localInsWithoutOutDuplicates =
            MiscTools.filterOutDuplicates(localIns, localOuts);
        final ImmutableList<JTerm> localVarsAtPre =
            localInsWithoutOutDuplicates.append(localOutsAtPre);
        final ImmutableList<JTerm> localVarsAtPost =
            localInsWithoutOutDuplicates.append(localOutsAtPost);
        final ProofObligationVars instantiationVars = generateProofObligationVariables(variables,
            exceptionParameter, baseHeap, localVarsAtPre, localVarsAtPost, services, tb);
        final IFProofObligationVars ifVars = new IFProofObligationVars(instantiationVars, services);
        final ExecutionContext execContext = instantiation.context();
        if (execContext == null) {
            throw new NullPointerException(
                "No execution context for the information flow block contract application.");
        }
        application.update(ifVars, execContext);

        // generate information flow contract application predicate and associated taclet
        final InfFlowBlockContractTacletBuilder ifContractBuilder =
            new InfFlowBlockContractTacletBuilder(services);
        ifContractBuilder.setContract(contract);
        ifContractBuilder.setExecutionContext(execContext);
        ifContractBuilder.setContextUpdate(); // updates are handled by setUpUsageGoal
        ifContractBuilder.setProofObligationVars(instantiationVars);
        final JTerm contractApplTerm = ifContractBuilder.buildContractApplPredTerm();
        Taclet informationFlowContractApp = ifContractBuilder.buildTaclet(infFlowGoal);

        // get infFlowAssumptions
        final JTerm infFlowPreAssumption = buildInfFlowPreAssumption(instantiationVars, localOuts,
            localOutsAtPre, tb.var(baseHeap), tb);
        final JTerm infFlowPostAssumption = buildInfFlowPostAssumption(instantiationVars, localOuts,
            localOutsAtPost, tb.var(baseHeap), contractApplTerm, tb);
        addProofObligation(infFlowGoal, proof, contract, ifVars, execContext, services);

        proof.addIFSymbol(contractApplTerm);
        proof.addIFSymbol(informationFlowContractApp);
        proof.addGoalTemplates(informationFlowContractApp);
        return new InfFlowValidityData(infFlowPreAssumption, infFlowPostAssumption,
            informationFlowContractApp);
    }

    protected void setUpInfFlowPartOfUsageGoal(final Goal usageGoal,
            InfFlowValidityData infFlowValitidyData, final JTerm contextUpdate,
            final JTerm remembranceUpdate, final JTerm anonymisationUpdate, final TermBuilder tb) {
        usageGoal.addTaclet(infFlowValitidyData.taclet, SVInstantiations.EMPTY_SVINSTANTIATIONS,
            true);
        final JTerm uAssumptions =
            tb.applySequential(new JTerm[] { contextUpdate, remembranceUpdate },
                tb.and(infFlowValitidyData.preAssumption,
                    tb.apply(anonymisationUpdate, infFlowValitidyData.postAssumption)));
        usageGoal.addFormula(new SequentFormula(uAssumptions), true, false);
    }

    /**
     *
     * @param contract a block contract.
     * @param goal the current goal.
     * @return {@code true} if the contract has already been applied.
     */
    protected static boolean contractApplied(final BlockContract contract, final Goal goal) {
        var po = getAppliedProofObligation(contract, goal);
        return switch (po) {
            case FunctionalBlockContractPO functionalBlockContractPO when contract.getBlock()
                    .equals(functionalBlockContractPO.getBlock()) ->
                true;
            case SymbolicExecutionPO symbolicExecutionPO -> {
                Goal initiatingGoal = symbolicExecutionPO.getInitiatingGoal();
                yield contractApplied(contract, initiatingGoal);
            }
            case BlockExecutionPO blockExecutionPO -> {
                Goal initiatingGoal = blockExecutionPO.getInitiatingGoal();
                yield contractApplied(contract, initiatingGoal);
            }
            case null, default -> false;
        };
    }


    static SequentFormula buildBodyPreservesSequent(
            InfFlowPOSnippetFactory f, InfFlowProof proof) {
        JTerm selfComposedExec =
            f.create(InfFlowPOSnippetFactory.Snippet.SELFCOMPOSED_BLOCK_WITH_PRE_RELATION);
        JTerm post = f.create(InfFlowPOSnippetFactory.Snippet.INF_FLOW_INPUT_OUTPUT_RELATION);
        final TermBuilder tb = proof.getServices().getTermBuilder();

        final JTerm finalTerm =
            tb.imp(tb.label(selfComposedExec, ParameterlessTermLabel.SELF_COMPOSITION_LABEL), post);
        proof.addLabeledIFSymbol(selfComposedExec);

        return new SequentFormula(finalTerm);
    }

    protected static ProofObligationVars generateProofObligationVariables(
            final AuxiliaryContract.Variables variables, final ProgramVariable exceptionParameter,
            final LocationVariable baseHeap, final ImmutableList<JTerm> localVarsAtPre,
            final ImmutableList<JTerm> localVarsAtPost, final Services services,
            final TermBuilder tb) {
        final boolean hasSelf = variables.self != null;
        final boolean hasRes = variables.result != null;
        final boolean hasExc = variables.exception != null;

        final LocationVariable remembranceHeap = variables.remembranceHeaps.get(baseHeap);
        if (remembranceHeap == null) {
            throw new NullPointerException(
                "No remembrance heap for the base heap " + baseHeap + ".");
        }
        final JTerm heapAtPre = tb.var(remembranceHeap);
        final Name heapAtPostName = new Name(tb.newName("heap_After_BLOCK"));
        final JTerm heapAtPost = tb.func(new JFunction(heapAtPostName, heapAtPre.sort(), SKOLEM));
        final JTerm selfAtPre =
            variables.self != null ? tb.var(variables.self) : tb.NULL();
        final JTerm selfAtPost = hasSelf ? buildAfterVar(selfAtPre, "BLOCK", services) : tb.NULL();

        final JTerm resultAtPre =
            variables.result != null ? tb.var(variables.result) : tb.NULL();
        final JTerm resultAtPost =
            hasRes ? buildAfterVar(resultAtPre, "BLOCK", services) : tb.NULL();
        final JTerm exceptionAtPre =
            variables.exception != null ? tb.var(variables.exception) : tb.NULL();
        final JTerm exceptionAtPost =
            hasExc ? buildAfterVar(exceptionAtPre, "BLOCK", services) : tb.NULL();

        // generate proof obligation variables
        final StateVars instantiationPreVars = new StateVars(hasSelf ? selfAtPre : null,
            localVarsAtPre, hasRes ? resultAtPre : null, hasExc ? exceptionAtPre : null, heapAtPre);
        final StateVars instantiationPostVars =
            new StateVars(hasSelf ? selfAtPost : null, localVarsAtPost,
                hasRes ? resultAtPost : null, hasExc ? exceptionAtPost : null, heapAtPost);
        final ProofObligationVars instantiationVars = new ProofObligationVars(instantiationPreVars,
            instantiationPostVars, tb.var(exceptionParameter), null, tb);
        return instantiationVars;
    }

    private static ImmutableList<JTerm> toTermList(Iterable<LocationVariable> pvs,
            TermBuilder tb) {
        ImmutableList<JTerm> result = ImmutableList.nil();
        for (final LocationVariable pv : pvs) {
            result = result.append(tb.var(pv));
        }
        return result;
    }

    protected static void addProofObligation(final Goal infFlowGoal, final InfFlowProof proof,
            final BlockContract contract, final IFProofObligationVars ifVars,
            final ExecutionContext ec, final Services services) {
        // create proof obligation
        InfFlowPOSnippetFactory infFlowFactory =
            POSnippetFactory.getInfFlowFactory(contract, ifVars.c1, ifVars.c2, ec, services);

        final SequentFormula poFormula =
            buildBodyPreservesSequent(infFlowFactory, proof);

        // add proof obligation to goal
        infFlowGoal.addFormula(poFormula, false, true);
    }

    /**
     *
     * @param collectedContracts a set of block contracts.
     * @param goal the current goal.
     * @return the set with all non-applicable contracts filtered out.
     */
    protected static ImmutableSet<BlockContract> filterAppliedContracts(
            final ImmutableSet<BlockContract> collectedContracts, final Goal goal) {
        ImmutableSet<BlockContract> result = DefaultImmutableSet.nil();
        for (BlockContract contract : collectedContracts) {
            if (!contractApplied(contract, goal) || InfFlowCheckInfo.isInfFlow(goal)) {
                result = result.add(contract);
            }
        }
        return result;
    }

    /*
     * Factory methods for information flow contracts.
     *
     * TODO These could be moved into a separate class (like BlockContractBuilders) to allow them to
     * be reused in other classes.
     */
    protected static @Nullable JTerm buildAfterVar(@Nullable JTerm varTerm, String suffix,
            Services services) {
        if (varTerm == null) {
            return null;
        }
        assert varTerm.op() instanceof LocationVariable;

        final TermBuilder tb = services.getTermBuilder();
        TypeReference resultType = ((LocationVariable) varTerm.op()).getTypeReference();
        if (resultType == null) {
            throw new NullPointerException("No type for the variable " + varTerm + ".");
        }
        if (!suffix.equalsIgnoreCase("")) {
            suffix = "_" + suffix;
        }
        String name = tb.newName(varTerm + "_After" + suffix);
        LocationVariable varAtPostVar =
            new LocationVariable(new ProgramElementName(name), resultType);
        register(varAtPostVar, services);
        JTerm varAtPost = tb.var(varAtPostVar);
        return varAtPost;
    }


    protected static ImmutableList<JTerm> buildLocalOutsAtPre(
            @Nullable ImmutableList<JTerm> varTerms,
            Services services) {
        if (varTerms == null || varTerms.isEmpty()) {
            return ImmutableList.nil();
        }
        final TermBuilder tb = services.getTermBuilder();
        ImmutableList<JTerm> renamedLocalOuts = ImmutableList.nil();
        for (JTerm varTerm : varTerms) {
            assert varTerm.op() instanceof LocationVariable;

            TypeReference resultType = ((LocationVariable) varTerm.op()).getTypeReference();
            if (resultType == null) {
                throw new NullPointerException("No type for the variable " + varTerm + ".");
            }

            String name = tb.newName(varTerm + "_Before");
            LocationVariable varAtPostVar =
                new LocationVariable(new ProgramElementName(name), resultType);
            register(varAtPostVar, services);
            JTerm varAtPost = tb.var(varAtPostVar);
            renamedLocalOuts = renamedLocalOuts.append(varAtPost);
        }
        return renamedLocalOuts;
    }

    protected static ImmutableList<JTerm> buildLocalOutsAtPost(
            @Nullable ImmutableList<JTerm> varTerms,
            Services services) {
        if (varTerms == null || varTerms.isEmpty()) {
            return ImmutableList.nil();
        }
        final TermBuilder tb = services.getTermBuilder();
        ImmutableList<JTerm> renamedLocalOuts = ImmutableList.nil();
        for (JTerm varTerm : varTerms) {
            assert varTerm.op() instanceof LocationVariable;

            TypeReference resultType = ((LocationVariable) varTerm.op()).getTypeReference();
            if (resultType == null) {
                throw new NullPointerException("No type for the variable " + varTerm + ".");
            }

            String name = tb.newName(varTerm + "_After");
            LocationVariable varAtPostVar =
                new LocationVariable(new ProgramElementName(name), resultType);
            register(varAtPostVar, services);
            JTerm varAtPost = tb.var(varAtPostVar);
            renamedLocalOuts = renamedLocalOuts.append(varAtPost);
        }
        return renamedLocalOuts;
    }

    protected static JTerm buildInfFlowPreAssumption(ProofObligationVars instVars,
            ImmutableList<JTerm> localOuts, @Nullable ImmutableList<JTerm> localOutsAtPre,
            JTerm baseHeap,
            final TermBuilder tb) {
        if (localOutsAtPre == null) {
            throw new NullPointerException("No local-outs-at-pre terms.");
        }
        JTerm beforeAssumptions = tb.equals(instVars.pre.heap, baseHeap);
        Iterator<JTerm> outsAtPre = localOutsAtPre.iterator();
        for (JTerm locOut : localOuts) {
            beforeAssumptions = tb.and(beforeAssumptions, tb.equals(outsAtPre.next(), locOut));
        }
        return beforeAssumptions;
    }

    protected static JTerm buildInfFlowPostAssumption(ProofObligationVars instVars,
            ImmutableList<JTerm> localOuts, @Nullable ImmutableList<JTerm> localOutsAtPost,
            JTerm baseHeap,
            JTerm applPredTerm, final TermBuilder tb) {
        if (localOutsAtPost == null) {
            throw new NullPointerException("No local-outs-at-post terms.");
        }
        JTerm resultEq = instVars.pre.result != null && instVars.post.result != null
                ? tb.equals(instVars.post.result, instVars.pre.result)
                : tb.tt();
        JTerm exceptionEq = instVars.pre.exception != null && instVars.post.exception != null
                ? tb.equals(instVars.post.exception, instVars.pre.exception)
                : tb.tt();
        JTerm selfEq = instVars.pre.self != null && instVars.post.self != null
                ? tb.equals(instVars.post.self, instVars.pre.self)
                : tb.tt();
        JTerm afterAssumptions =
            tb.and(tb.equals(instVars.post.heap, baseHeap), selfEq, resultEq, exceptionEq);
        Iterator<JTerm> outAtPost = localOutsAtPost.iterator();
        for (JTerm locOut : localOuts) {
            afterAssumptions = tb.and(afterAssumptions, tb.equals(outAtPost.next(), locOut));
        }
        afterAssumptions = tb.and(afterAssumptions, applPredTerm);

        return afterAssumptions;
    }



    protected static class InfFlowValidityData {
        final JTerm preAssumption;
        final JTerm postAssumption;
        final Taclet taclet;

        public InfFlowValidityData(final JTerm preAssumption, final JTerm postAssumption,
                final Taclet taclet) {
            this.preAssumption = preAssumption;
            this.postAssumption = postAssumption;
            this.taclet = taclet;
        }
    }

    public static class InfFlowBlockContractInternalBuiltInRuleApp
            extends BlockContractInternalBuiltInRuleApp<InfFlowBlockContractInternalRule> {
        protected @Nullable IFProofObligationVars infFlowVars;

        public InfFlowBlockContractInternalBuiltInRuleApp(InfFlowBlockContractInternalRule rule,
                @Nullable PosInOccurrence occurrence) {
            super(rule, requireOccurrence(occurrence));
        }

        public InfFlowBlockContractInternalBuiltInRuleApp(InfFlowBlockContractInternalRule rule,
                @Nullable PosInOccurrence occurrence,
                @Nullable ImmutableList<PosInOccurrence> ifInstantiations,
                @Nullable JavaStatement statement, @Nullable BlockContract contract,
                @Nullable List<LocationVariable> heaps) {
            super(rule, requireOccurrence(occurrence), ifInstantiations, statement, contract,
                heaps);
        }

        private static PosInOccurrence requireOccurrence(@Nullable PosInOccurrence occurrence) {
            if (occurrence == null) {
                throw new NullPointerException(
                    "No position in occurrence for the information flow block contract rule app.");
            }
            return occurrence;
        }

        /**
         *
         * @return set of four sets of ProofObligationVars necessary for information flow proofs.
         */
        public @Nullable IFProofObligationVars getInformationFlowProofObligationVars() {
            return infFlowVars;
        }

        /**
         * Sets the proof obligation variables and execution context to new values.
         *
         * @param vars new proof obligation variables.
         * @param context new execution context.
         */
        public void update(IFProofObligationVars vars, ExecutionContext context) {
            this.infFlowVars = vars;
            this.context = context;
        }
    }
}
