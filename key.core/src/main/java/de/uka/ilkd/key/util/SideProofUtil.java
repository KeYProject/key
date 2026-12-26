/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import java.util.HashMap;
import java.util.Objects;

import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.proof.init.ProofInputException;
import de.uka.ilkd.key.proof.mgt.AxiomJustification;
import de.uka.ilkd.key.proof.mgt.ProofEnvironment;
import de.uka.ilkd.key.proof.mgt.RuleJustification;
import de.uka.ilkd.key.proof.mgt.RuleJustificationInfo;
import de.uka.ilkd.key.rule.BuiltInRule;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.settings.ProofSettings;

import org.key_project.logic.Choice;
import org.key_project.prover.sequent.Sequent;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public final class SideProofUtil {
    /**
     * Forbid instances.
     */
    private SideProofUtil() {
    }

    /**
     * Creates a copy of the {@link ProofEnvironment} of the given {@link Proof} which has his own
     * {@link OneStepSimplifier} instance. Such copies are required for instance during parallel
     * usage of site proofs because {@link OneStepSimplifier} has an internal state.
     *
     * @param source The {@link Proof} to copy its {@link ProofEnvironment}.
     * @param enableChoices The {@link Choice}s that should be changed w.r.t. those derived from
     *        {@link Proof#getInitConfig()}
     * @return The created {@link ProofEnvironment} which is a copy of the environment of the given
     *         {@link Proof} but with its own {@link OneStepSimplifier} instance.
     */
    @SuppressWarnings("unchecked")
    public static ProofEnvironment cloneProofEnvironmentWithOwnOneStepSimplifier(
            final Proof source, final Choice... enableChoices) {
        assert !source.isDisposed();
        // Get required source instances
        final InitConfig sourceInitConfig =
            Objects.requireNonNull(source.getInitConfig(), "no init config from " + source);
        final RuleJustificationInfo sourceJustiInfo = sourceInitConfig.getJustifInfo();
        // Create new profile which has separate OneStepSimplifier instance
        JavaProfile profile = new JavaProfile();
        // Create new InitConfig
        final InitConfig initConfig = new InitConfig(source.getServices().copy(profile, false));
        // Set modified taclet options in which runtime exceptions are banned.
        ImmutableSet<Choice> choices = sourceInitConfig.getActivatedChoices();
        for (Choice enabled : enableChoices) {
            choices = activateChoice(choices, enabled);
        }
        initConfig.setActivatedChoices(choices);
        // Initialize InitConfig with settings from the original InitConfig.
        final ProofSettings sourceSettings = sourceInitConfig.getSettings();
        final ProofSettings clonedSettings =
            sourceSettings != null ? new ProofSettings(sourceSettings) : null;
        initConfig.setSettings(clonedSettings);
        initConfig.setTaclet2Builder(
            new HashMap<>(sourceInitConfig.getTaclet2Builder()));
        initConfig.setTaclets(sourceInitConfig.getTaclets());
        // Create new ProofEnvironment and initialize it with values from initial one.
        ProofEnvironment env = new ProofEnvironment(initConfig);
        for (Taclet taclet : initConfig.activatedTaclets()) {
            initConfig.getJustifInfo().addJustification(taclet,
                Objects.requireNonNull(sourceJustiInfo.getJustification(taclet),
                    "no justification for " + taclet));
        }
        for (BuiltInRule rule : initConfig.builtInRules()) {
            RuleJustification origJusti = sourceJustiInfo.getJustification(rule);
            if (origJusti == null) {
                assert rule instanceof OneStepSimplifier;
                origJusti = AxiomJustification.INSTANCE;
            }
            initConfig.getJustifInfo().addJustification(rule, origJusti);
        }
        return env;
    }

    /**
     * removes all choices with the same category as {@code choiceToActivate} from {@code choices}
     * and adds {@code choiceToActivate} to the set
     *
     * @param choices the currently active choices
     * @param choiceToActivate the {@link Choice} to activate
     * @return the set of choices with {@code choiceToActivate} added (i.e.,
     *         {@code choices.contains(choiceToActivate)} will return true) and all other choices of
     *         the same category removed
     */
    public static ImmutableSet<Choice> activateChoice(ImmutableSet<Choice> choices,
            Choice choiceToActivate) {
        boolean alreadySet = false;
        for (Choice choice : choices) {
            if (choiceToActivate.equals(choice)) {
                alreadySet = true;
            } else if (choice.category().equals(choiceToActivate.category())) {
                choices = choices.remove(choice);
            }
        }
        if (!alreadySet) {
            choices = choices.add(choiceToActivate);
        }
        return choices;
    }

    /**
     * Creates a new {@link ProofStarter} which contains a new site proof of the given
     * {@link Proof}.
     *
     * @param sideProofEnvironment The given {@link ProofEnvironment} of the side proof.
     * @param sequentToProve The {@link Sequent} to proof in a new site proof.
     * @param proofName An optional name for the newly created {@link Proof}.
     * @return The created {@link ProofStarter} with the site proof.
     * @throws ProofInputException Occurred Exception.
     */
    public static ProofStarter createSideProof(ProofEnvironment sideProofEnvironment,
            Sequent sequentToProve, @Nullable String proofName) throws ProofInputException {
        // Make sure that valid parameters are given
        // Create ProofStarter
        ProofStarter starter = new ProofStarter(false);
        // Side proofs run under a tight step/timeout budget; pin them to the single-threaded
        // prover so their pass/fail outcome (and remaining open goals for term simplification)
        // is deterministic regardless of the worker schedule.
        starter.setAllowParallel(false);
        // Configure ProofStarter
        // TODO: Avoid proof environment use only InitConfig
        starter.init(sequentToProve, sideProofEnvironment, proofName);
        return starter;
    }
}
