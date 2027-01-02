/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import java.util.Objects;

import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.init.ProofInputException;
import de.uka.ilkd.key.proof.init.ProofOblInput;
import de.uka.ilkd.key.proof.io.AutoSaver;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.proof.mgt.ProofEnvironment;
import de.uka.ilkd.key.prover.impl.AutoProvers;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.strategy.StrategyFactory;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.prover.engine.ProofSearchInformation;
import org.key_project.prover.engine.ProverCore;
import org.key_project.prover.engine.ProverTaskListener;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.Strategy;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This class encapsulates the registration of a proof for a given problem. It then starts a proof
 * attempt.
 * <p>
 * After the proof attempt stops (successfully or not) the side proof is by default unregistered,
 * but can be accessed via this class.
 * </p>
 *
 * @author Richard Bubel
 */
@NullMarked
public class ProofStarter {

    /**
     * Proof obligation for a given formula or sequent
     */
    public static class UserProvidedInput implements ProofOblInput {

        private static final KeyAst.@Nullable Declarations EMPTY_PROOF_HEADER = null;
        private final ProofEnvironment env;
        private final Sequent seq;
        private final String proofName;

        public UserProvidedInput(Sequent seq, ProofEnvironment env) {
            this(seq, env, null);
        }

        /**
         * @param seq the sequent to prove
         * @param env the proof environment
         * @param proofName the name of the proof (may be {@code null})
         */
        @SuppressWarnings({ "NullAway", "return.type.incompatible",
            "argument.type.incompatible" }) // printAnything tolerates a missing Services (null env)
        public UserProvidedInput(Sequent seq, ProofEnvironment env, @Nullable String proofName) {
            this.seq = seq;
            this.env = env;
            this.proofName = proofName != null ? proofName
                    : "ProofObligation for " + ProofSaver.printAnything(seq, null);
        }

        public UserProvidedInput(JTerm formula, ProofEnvironment env) {
            this(
                JavaDLSequentKit.createSuccSequent(
                    ImmutableList.<SequentFormula>singleton(new SequentFormula(formula))),
                env);
        }

        @Override
        public String name() {
            return proofName;
        }

        @Override
        public void readProblem() throws ProofInputException {
        }


        private Proof createProof(String proofName) {

            final InitConfig initConfig = env.getInitConfigForEnvironment().deepCopy();

            return new Proof(proofName, seq, EMPTY_PROOF_HEADER, initConfig.createTacletIndex(),
                initConfig.createBuiltInRuleIndex(), initConfig);
        }


        @Override
        public ProofAggregate getPO() throws ProofInputException {
            final Proof proof = createProof(proofName);
            return ProofAggregate.createProofAggregate(proof,
                "ProofAggregate for claim: " + proof.name());
        }

        @Override
        public boolean implies(ProofOblInput po) {
            return this == po;
        }

        /**
         * {@inheritDoc}
         */
        @Override
        public @Nullable KeYJavaType getContainerType() {
            return null;
        }
    }

    private @Nullable Proof proof;

    private int maxSteps = 2000;

    private long timeout = -1L;

    private @Nullable final ProverTaskListener ptl;

    private @Nullable AutoSaver autoSaver;

    private @Nullable Strategy<@NonNull Goal> strategy;

    /**
     * whether the parallel prover may be used for this run; {@code false} pins the run to the
     * single-threaded {@link de.uka.ilkd.key.prover.impl.ApplyStrategy}. Side proofs run under a
     * tight step/timeout budget, so they must stay single-threaded to keep their pass/fail outcome
     * (and, for term simplification, the resulting open goals) deterministic; see
     * {@link de.uka.ilkd.key.util.SideProofUtil#createSideProof}.
     */
    private boolean allowParallel = true;

    /**
     * creates an instance of the ProofStarter
     *
     * @param useAutoSaver boolean indicating whether the proof shall be auto saved
     */
    public ProofStarter(boolean useAutoSaver) {
        this(null, useAutoSaver);
    }

    /**
     * creates an instance of the ProofStarter
     *
     * @param ptl the ProverTaskListener to be informed about certain events
     * @param useAutoSaver boolean indicating whether the proof shall be auto saved
     */
    public ProofStarter(@Nullable ProverTaskListener ptl, boolean useAutoSaver) {
        this.ptl = ptl;
        if (useAutoSaver) {
            autoSaver = AutoSaver.getDefaultInstance();
        }
    }

    /**
     * creates a new proof object for formulaToProve and registers it in the given environment
     *
     * @throws ProofInputException if the proof obligation generation fails
     */
    public void init(JTerm formulaToProve, ProofEnvironment env) throws ProofInputException {
        final ProofOblInput input = new UserProvidedInput(formulaToProve, env);
        proof = Objects.requireNonNull(
            Objects.requireNonNull(input.getPO(), "proof obligation").getFirstProof(), "proof");
        proof.setEnv(env);
    }

    /**
     * creates a new proof object for sequentToProve and registers it in the given environment
     *
     * @throws ProofInputException if the proof obligation generation fails
     */
    public void init(Sequent sequentToProve, ProofEnvironment env, @Nullable String proofName)
            throws ProofInputException {
        final ProofOblInput input = new UserProvidedInput(sequentToProve, env, proofName);
        proof = Objects.requireNonNull(
            Objects.requireNonNull(input.getPO(), "proof obligation").getFirstProof(), "proof");
        proof.setEnv(env);
    }

    /**
     * set timeout for the proof search; the value {@code -1} disables the timeout
     *
     * @param timeout long specifying the time limit in milliseconds (ms)
     */
    public void setTimeout(long timeout) {
        this.timeout = timeout;
    }

    /**
     * Returns the maximal steps to be performed.
     *
     * @return The maximal steps to be performed.
     */
    public int getMaxRuleApplications() {
        return this.maxSteps;
    }

    /**
     * set maximal steps to be performed
     *
     * @param maxSteps the maximal proof steps (rule applications) to be applied during proof search
     */
    public void setMaxRuleApplications(int maxSteps) {
        this.maxSteps = maxSteps;
    }

    public void setStrategy(@Nullable Strategy<@NonNull Goal> strategy) {
        this.strategy = strategy;
    }

    /**
     * Controls whether the parallel prover may be used for this proof attempt. Pass {@code false}
     * for tight-budget side proofs so their outcome is deterministic regardless of thread schedule.
     *
     * @param allowParallel whether the parallel prover may be used at all for this run
     */
    public void setAllowParallel(boolean allowParallel) {
        this.allowParallel = allowParallel;
    }

    /**
     * Initializes the strategy with the provided settings. The proof object must be created at that
     * point.
     *
     * @param sp the Strategy properties to be used for the proof search
     * @throws NullPointerException if the proof object is not yet created
     */
    public void setStrategyProperties(StrategyProperties sp) {
        final Proof proofNonNull = Objects.requireNonNull(proof, "proof not created");
        final InitConfig initConfig =
            Objects.requireNonNull(proofNonNull.getInitConfig(), "init config");
        final Profile profile = Objects.requireNonNull(initConfig.getProfile(), "profile");
        StrategyFactory factory = strategy != null ? profile.getStrategyFactory(strategy.name())
                : profile.getDefaultStrategyFactory();
        setStrategy(Objects.requireNonNull(factory, "strategy factory").create(proofNonNull, sp));
    }

    /**
     * Starts proof attempt. The proof object must be created at that point.
     *
     * @return the proof after the attempt terminated
     *
     * @throws NullPointerException if the proof object is not yet created
     */
    public ProofSearchInformation<Goal> start() {
        return start(java.util.Objects.requireNonNull(proof).openGoals());
    }

    /**
     * Starts the proof attempt. The proof object must be created at that point.
     *
     * @return the proof after the attempt terminated
     * @throws NullPointerException if the proof object is not yet created
     */
    public ProofSearchInformation<Goal> start(ImmutableList<Goal> goals) {
        final Proof proofNonNull = Objects.requireNonNull(proof, "proof not created");
        final Profile profile =
            java.util.Objects.requireNonNull(proof.getInitConfig()).getProfile();

        if (strategy == null) {
            StrategyFactory factory = Objects.requireNonNull(
                java.util.Objects.requireNonNull(profile).getDefaultStrategyFactory(),
                "strategy factory");
            StrategyProperties sp = Objects.requireNonNull(factory.getSettingsDefinition(),
                "settings definition").getDefaultPropertiesFactory()
                    .createDefaultStrategyProperties();
            strategy = factory.create(proofNonNull, sp);
        }

        final var activeStrategy = Objects.requireNonNull(strategy, "strategy");
        proofNonNull.setActiveStrategy(activeStrategy);

        // It is important that OSS is refreshed AFTER the strategy has been
        // set!
        OneStepSimplifier.refreshOSS(proofNonNull);

        var goalChooser = java.util.Objects.requireNonNull(profile)
                .<Goal>getSelectedGoalChooserBuilder().create();
        ProverCore<Goal> prover =
            AutoProvers.create(goalChooser, profile, allowParallel);
        if (ptl != null) {
            prover.addProverTaskObserver(ptl);
        }
        if (autoSaver != null) {
            autoSaver.setProof(proofNonNull);
            prover.addProverTaskObserver(autoSaver);
        }

        ProofSearchInformation<Goal> result;

        result = prover.start(proofNonNull, goals, maxSteps, timeout,
            activeStrategy.isStopAtFirstNonCloseableGoal());

        if (result.isError()) {
            throw new RuntimeException(
                "Proof attempt failed due to exception:" + result.getException(),
                result.getException());
        }

        if (ptl != null) {
            prover.removeProverTaskObserver(ptl);
        }
        if (autoSaver != null) {
            prover.removeProverTaskObserver(autoSaver);
            releaseAutoSaver();
        }

        return result;
    }

    /**
     * Releases the proof reference held by the auto saver once the run has ended.
     * <p>
     * {@link AutoSaver#setProof} declares its parameter non-null, but the auto saver tolerates a
     * {@code null} proof (its {@code taskProgress} guards on it) and releasing the reference
     * exactly this way is main's documented cleanup; the wider {@code @NonNull} contract in
     * {@code AutoSaver} is therefore not relied upon here.
     */
    @SuppressWarnings({ "NullAway", "return.type.incompatible", "argument.type.incompatible",
        "dereference.of.nullable" }) // AutoSaver tolerates a null proof; releasing after the run
    private void releaseAutoSaver() {
        autoSaver.setProof(null);
    }

    /**
     * Initializes the proof starter with the provided proof object. All settings for the proof
     * search
     * are queried from the proof object
     *
     * @param proof the {@link Proof} on which to run the proof attempt
     */
    public void init(Proof proof) {
        this.proof = proof;
        this.setMaxRuleApplications(proof.getSettings().getStrategySettings().getMaxSteps());
        this.setTimeout(proof.getSettings().getStrategySettings().getTimeout());
        this.setStrategy(proof.getActiveStrategy());
    }

    /**
     * Returns the managed side {@link Proof}.
     *
     * @return The managed side {@link Proof}.
     */
    public @Nullable Proof getProof() {
        return proof;
    }
}
