/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.util.List;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.TermLabelState;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.Transformer;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.init.FunctionalLoopContractPO;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.mgt.ComplexRuleJustificationBySpec;
import de.uka.ilkd.key.proof.mgt.RuleJustificationBySpec;
import de.uka.ilkd.key.proof.rules.ComplexJustificationable;
import de.uka.ilkd.key.rule.AuxiliaryContractBuilders.ConditionsAndClausesBuilder;
import de.uka.ilkd.key.rule.AuxiliaryContractBuilders.GoalsConfigurator;
import de.uka.ilkd.key.rule.AuxiliaryContractBuilders.UpdatesBuilder;
import de.uka.ilkd.key.rule.AuxiliaryContractBuilders.VariablesCreatorAndRegistrar;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.LoopContract;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.LogicServices;
import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.prover.rules.RuleAbortException;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.java.ArrayUtil;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * <p>
 * Rule for the application of {@link LoopContract}s.
 * </p>
 *
 * <p>
 * This splits the goal into two branches:
 * <ol>
 * <li>Precondition</li>
 * <li>Usage</li>
 * </ol>
 * </p>
 *
 * <p>
 * The validity of all {@link LoopContract}s that were used in the application of this rule must be
 * proven in a {@link FunctionalLoopContractPO} before the current proof is considered closed.
 * </p>
 *
 * @see LoopContractExternalBuiltInRuleApp
 *
 * @author lanzinger
 */
@NullMarked
// EISOP: this legacy code path carries null in slots declared non-null
@SuppressWarnings({ "assignment.type.incompatible", "type.argument.type.incompatible" })
public final class LoopContractExternalRule extends AbstractLoopContractRule
        implements ComplexJustificationable {

    /**
     * The only instance of this class.
     */
    public static final LoopContractExternalRule INSTANCE = new LoopContractExternalRule();

    /**
     * This rule's name.
     */
    private static final Name NAME = new Name("Loop Contract (External)");

    /**
     * Single-entry memo to avoid recomputing the instantiation between the applicability check and
     * the application of the same focus term. Thread-local because this rule's {@link #INSTANCE} is
     * a shared singleton and {@code instantiate} is reached from the applicability check off the
     * parallel prover's commit lock: a plain field pair raced across concurrent workers and could
     * hand one worker another goal's instantiation. Confined to the worker thread it preserves the
     * memo (applicability and apply run on the same worker).
     *
     * @see #getLastFocusTerm()
     */
    private final ThreadLocal<JTerm> lastFocusTerm = new ThreadLocal<>();

    /**
     * @see #getLastInstantiation()
     */
    private final ThreadLocal<Instantiation> lastInstantiation = new ThreadLocal<>();

    private LoopContractExternalRule() {
    }

    /**
     *
     * @param contextUpdate the context update.
     * @param heaps the heaps.
     * @param anonymisationHeaps the anonymization heaps.
     * @param variables the variables.
     * @param modifiableClauses the modifiable clauses.
     * @param services services.
     * @return the updates for the usage branch.
     */
    private static JTerm[] createUpdates(final JTerm contextUpdate,
            final List<LocationVariable> heaps,
            final Map<LocationVariable, Function> anonymisationHeaps,
            final LoopContract.Variables variables,
            final Map<LocationVariable, JTerm> modifiableClauses, final Services services) {
        final UpdatesBuilder updatesBuilder = new UpdatesBuilder(variables, services);
        final JTerm remembranceUpdate = updatesBuilder.buildRemembranceUpdate(heaps);
        final JTerm anonymisationUpdate =
            updatesBuilder.buildAnonOutUpdate(anonymisationHeaps, modifiableClauses);
        return new JTerm[] { contextUpdate, remembranceUpdate, anonymisationUpdate };
    }

    /**
     *
     * @param selfTerm the self term.
     * @param contract the loop contract being applied.
     * @param heaps the heaps.
     * @param localInVariables all free program variables in the block.
     * @param conditionsAndClausesBuilder a ConditionsAndClausesBuilder.
     * @param services services.
     * @return the preconditions.
     */
    private static JTerm[] createPreconditions(final @Nullable JTerm selfTerm,
            final LoopContract contract, final List<LocationVariable> heaps,
            final ImmutableSet<LocationVariable> localInVariables,
            final ConditionsAndClausesBuilder conditionsAndClausesBuilder,
            final Services services) {
        final JTerm precondition = conditionsAndClausesBuilder.buildPrecondition();
        final JTerm wellFormedHeapsCondition =
            conditionsAndClausesBuilder.buildWellFormedHeapsCondition();
        final JTerm reachableInCondition =
            conditionsAndClausesBuilder.buildReachableInCondition(localInVariables);
        final JTerm selfConditions = conditionsAndClausesBuilder.buildSelfConditions(heaps,
            contract.getMethod(), contract.getKJT(), selfTerm, services);
        return new JTerm[] { precondition, wellFormedHeapsCondition, reachableInCondition,
            selfConditions };
    }

    /**
     *
     * @param localOutVariables all free program variables modified by the block.
     * @param anonymisationHeaps the anonymization heaps.
     * @param conditionsAndClausesBuilder a ConditionsAndClausesBuilder.
     * @return preconditions for the usage branch.
     */
    private static JTerm[] createUsageAssumptions(
            final ImmutableSet<LocationVariable> localOutVariables,
            final Map<LocationVariable, Function> anonymisationHeaps,
            final ConditionsAndClausesBuilder conditionsAndClausesBuilder) {
        final JTerm postcondition = conditionsAndClausesBuilder.buildPostcondition();
        final JTerm wellFormedAnonymisationHeapsCondition = conditionsAndClausesBuilder
                .buildWellFormedAnonymisationHeapsCondition(anonymisationHeaps);
        final JTerm reachableOutCondition =
            conditionsAndClausesBuilder.buildReachableOutCondition(localOutVariables);
        final JTerm atMostOneFlagSetCondition =
            conditionsAndClausesBuilder.buildAtMostOneFlagSetCondition();
        return new JTerm[] { postcondition, wellFormedAnonymisationHeapsCondition,
            reachableOutCondition, atMostOneFlagSetCondition };
    }

    @Override
    public @Nullable JTerm getLastFocusTerm() {
        return lastFocusTerm.get();
    }

    @Override
    protected void setLastFocusTerm(JTerm lastFocusTerm) {
        this.lastFocusTerm.set(lastFocusTerm);
    }

    @Override
    public @Nullable Instantiation getLastInstantiation() {
        return lastInstantiation.get();
    }

    @Override
    public Name name() {
        return NAME;
    }

    @Override
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    protected void setLastInstantiation(@Nullable Instantiation lastInstantiation) {
        this.lastInstantiation.set(lastInstantiation);
    }

    @Override
    public LoopContractExternalBuiltInRuleApp<?> createApp(@Nullable PosInOccurrence pos,
            LogicServices services) {
        return new LoopContractExternalBuiltInRuleApp<>(this,
            java.util.Objects.requireNonNull(pos));
    }

    @Override
    public boolean isApplicable(final Goal goal,
            final @Nullable PosInOccurrence occurrence) {
        // a {@code null} occurrence is not an occurrence at the top level of the succedent, i.e.
        // the same outcome {@code occursNotAtTopLevelInSuccedent} computes below; making it
        // explicit lets the flow analysis refine the occurrence for the subsequent lookups
        if (occurrence == null) {
            return false;
        }
        if (occursNotAtTopLevelInSuccedent(occurrence)) {
            return false;
        } else if (Transformer.inTransformer(occurrence)) {
            return false;
        } else {
            final Instantiation instantiation =
                instantiate((JTerm) occurrence.subTerm(), goal);

            if (instantiation == null) {
                return false;
            }

            final ImmutableSet<LoopContract> contracts =
                getApplicableContracts(instantiation, goal, goal.proof().getServices());

            for (LoopContract contract : contracts) {
                if (contract.getHead() == null && !contract.isInternalOnly()) {
                    return true;
                }
            }
            return false;
        }
    }

    // The self term is absent for static methods and {@code setInstantiationSelf} (in the
    // out-of-scope speclang package) stores it as-is; the conditions builders null-check it.
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    @Override
    public ImmutableList<Goal> apply(final Goal goal,
            final RuleApp ruleApp) throws RuleAbortException {
        assert ruleApp instanceof LoopContractExternalBuiltInRuleApp;
        LoopContractExternalBuiltInRuleApp<?> application =
            (LoopContractExternalBuiltInRuleApp<?>) ruleApp;

        final PosInOccurrence pio = Objects.requireNonNull(application.posInOccurrence(),
            "loop contract app requires an occurrence");
        final Instantiation instantiation = Objects.requireNonNull(
            instantiate((JTerm) pio.subTerm(), goal), "no loop instantiation");
        final LoopContract contract = Objects.requireNonNull(application.getContract(),
            "no loop contract set for rule application");
        contract.setInstantiationSelf(instantiation.self());

        assert contract.isOnBlock() && contract.getBlock().equals(instantiation.statement())
                || !contract.isOnBlock() && contract.getLoop().equals(instantiation.statement());

        final var services = goal.getOverlayServices();
        final List<LocationVariable> heaps = Objects.requireNonNull(application.getHeapContext(),
            "no heap context for rule application");
        final ImmutableSet<LocationVariable> localInVariables =
            MiscTools.getLocalIns(instantiation.statement(), services);
        final ImmutableSet<LocationVariable> localOutVariables =
            MiscTools.getLocalOuts(instantiation.statement(), services);
        final Map<LocationVariable, Function> anonymisationHeaps =
            createAndRegisterAnonymisationVariables(heaps, contract, services);
        final LoopContract.Variables variables =
            new VariablesCreatorAndRegistrar(goal, contract.getPlaceholderVariables())
                    .createAndRegister(instantiation.self(), true);

        final ConditionsAndClausesBuilder conditionsAndClausesBuilder =
            new ConditionsAndClausesBuilder(contract, heaps, variables, instantiation.self(),
                services);
        final Map<LocationVariable, JTerm> modifiableClauses =
            conditionsAndClausesBuilder.buildModifiableClauses();

        final JTerm[] preconditions = createPreconditions(instantiation.self(), contract, heaps,
            localInVariables, conditionsAndClausesBuilder, services);
        final JTerm[] assumptions = createUsageAssumptions(localOutVariables, anonymisationHeaps,
            conditionsAndClausesBuilder);
        final JTerm freePostcondition = conditionsAndClausesBuilder.buildFreePostcondition();
        final JTerm[] updates = createUpdates(instantiation.update(), heaps, anonymisationHeaps,
            variables, modifiableClauses, services);

        final ImmutableList<Goal> result;
        final GoalsConfigurator configurator =
            new GoalsConfigurator(application, new TermLabelState(), instantiation,
                contract.getLabels(), variables, application.posInOccurrence(), services, this);

        result = goal.split(2);

        configurator.setUpPreconditionGoal(result.tail().head(), updates[0], preconditions);
        configurator.setUpUsageGoal(result.head(), updates,
            ArrayUtil.add(assumptions, freePostcondition));

        final InitConfig initConfig = Objects.requireNonNull(goal.proof().getInitConfig(),
            "no initial configuration");
        final ComplexRuleJustificationBySpec cjust = Objects.requireNonNull(
            (ComplexRuleJustificationBySpec) initConfig.getJustifInfo().getJustification(this),
            "no rule justification for rule application");

        for (Contract c : contract.getFunctionalContracts()) {
            cjust.add(application, new RuleJustificationBySpec(c));
        }

        return result;
    }
}
