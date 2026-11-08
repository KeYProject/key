/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.control;

import de.uka.ilkd.key.macros.ProofMacro;
import de.uka.ilkd.key.macros.ProofMacroFinishedInfo;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofEvent;
import de.uka.ilkd.key.prover.impl.ApplyStrategy;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.prover.engine.ProverTaskListener;
import org.key_project.prover.engine.TaskFinishedInfo;
import org.key_project.prover.engine.TaskStartedInfo.TaskKind;
import org.key_project.prover.engine.impl.DefaultTaskStartedInfo;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The default implementation of {@link ProofControl}.
 *
 * @author Martin Hentschel
 */
@NullMarked
public class DefaultProofControl extends AbstractProofControl {
    private static final org.slf4j.Logger LOGGER =
        org.slf4j.LoggerFactory.getLogger(DefaultProofControl.class);

    /**
     * The {@link UserInterfaceControl} in which this {@link ProofControl} is used.
     */
    private final UserInterfaceControl ui;

    /**
     * The currently running {@link Thread}, or {@code null} if no auto mode / macro run is active.
     * {@code volatile} so the null-out from the run thread's {@code finally} is visible to callers
     * of {@link #isInAutoMode()} / {@link #startAutoMode} / {@link #runMacro} on other threads.
     */
    private volatile @Nullable Thread autoModeThread;

    /**
     * Constructor.
     *
     * @param ui The {@link UserInterfaceControl} in which this {@link ProofControl} is used.
     * @param defaultProverTaskListener The default {@link ProverTaskListener} which will be added
     *        to all started {@link ApplyStrategy} instances.
     */
    public DefaultProofControl(UserInterfaceControl ui,
            DefaultUserInterfaceControl defaultProverTaskListener) {
        super(defaultProverTaskListener);
        this.ui = ui;
    }

    /**
     * Constructor.
     *
     * @param ui The {@link UserInterfaceControl} in which this {@link ProofControl} is used.
     * @param defaultProverTaskListener The default {@link ProverTaskListener} which will be added
     *        to all started {@link ApplyStrategy} instances.
     * @param ruleCompletionHandler An optional {@link RuleCompletionHandler}.
     */
    public DefaultProofControl(UserInterfaceControl ui,
            DefaultUserInterfaceControl defaultProverTaskListener,
            @Nullable RuleCompletionHandler ruleCompletionHandler) {
        super(defaultProverTaskListener, ruleCompletionHandler);
        this.ui = ui;
    }

    @Override
    public synchronized void startAutoMode(Proof proof, ImmutableList<Goal> goals,
            @Nullable ProverTaskListener ptl) {
        if (proof.isErroneous()) {
            // A previous run marked the proof erroneous (an essential proof listener failed); it
            // may be inconsistent, so no new search is started. The proof can still be saved.
            LOGGER.warn("Refusing to start auto mode: proof {} is marked erroneous.", proof.name());
            return;
        }
        if (!isInAutoMode()) {
            autoModeThread = new AutoModeThread(proof, goals, ptl);
            autoModeThread.start();
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * The auto-mode thread is running whenever auto mode is active, which is checked here; the
     * dereference of the (nullable) thread field is suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "nullness:dereference.of.nullable" })
    public synchronized void stopAutoMode() {
        if (isInAutoMode()) {
            autoModeThread.interrupt();
        }
    }

    @Override
    public void waitWhileAutoMode() {
        Thread running;
        while ((running = autoModeThread) != null) {
            try {
                running.join();
            } catch (InterruptedException e) {
            }
        }
    }

    @Override
    public boolean isInAutoMode() {
        return autoModeThread != null;
    }

    private class AutoModeThread extends Thread {
        private final Proof proof;

        private final ImmutableList<Goal> goals;

        private final @Nullable ProverTaskListener ptl;

        public AutoModeThread(Proof proof, ImmutableList<Goal> goals,
                @Nullable ProverTaskListener ptl) {
            this.proof = proof;
            this.goals = goals;
            this.ptl = ptl;
        }

        @Override
        public void run() {
            try {
                fireAutoModeStarted(new ProofEvent(proof));
                ProofStarter starter = ptl != null
                        ? new ProofStarter(
                            new CompositePTListener(getDefaultProverTaskListener(), ptl), false)
                        : new ProofStarter(getDefaultProverTaskListener(), false);
                starter.init(proof);
                if (goals != null) {
                    starter.start(goals);
                } else {
                    starter.start();
                }
            } finally {
                autoModeThread = null;
                fireAutoModeStopped(new ProofEvent(proof));
            }
        }
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public synchronized void runMacro(Node node, ProofMacro macro,
            @Nullable PosInOccurrence posInOcc) {
        Proof proof = node.proof();
        if (proof.isErroneous()) {
            // A previous run marked the proof erroneous (an essential proof listener failed); it
            // may be inconsistent, so no new search is started. The proof can still be saved.
            LOGGER.warn("Refusing to run macro: proof {} is marked erroneous.", proof.name());
            return;
        }
        if (!isInAutoMode()) {
            autoModeThread = new MacroThread(node, macro, posInOcc);
            autoModeThread.start();
        }
    }

    private class MacroThread extends Thread {
        private final Node node;

        private final ProofMacro macro;

        private final @Nullable PosInOccurrence posInOcc;

        public MacroThread(Node node, ProofMacro macro, @Nullable PosInOccurrence posInOcc) {
            this.node = node;
            this.macro = macro;
            this.posInOcc = posInOcc;
        }

        /**
         * {@inheritDoc}
         * <p>
         * The finished task info may be {@code null} when the macro failed before producing a
         * result: it is only assigned once {@link ProofMacro#applyTo} returned, yet the listener is
         * still notified of the task's end as a best-effort cleanup. Listeners are expected to
         * tolerate a {@code null} finished info (the GUI's finished-event handling explicitly
         * checks for it), so the nullable argument is passed through deliberately and the warning
         * is suppressed with a scoped key.
         */
        @Override
        @SuppressWarnings({ "NullAway", "nullness:argument.type.incompatible" })
        public void run() {
            Proof proof = node.proof();
            ProverTaskListener ptl = getDefaultProverTaskListener();
            TaskFinishedInfo info = null;
            try {
                fireAutoModeStarted(new ProofEvent(proof));
                info = ProofMacroFinishedInfo.getDefaultInfo(macro, proof);
                if (ptl != null) {
                    ptl.taskStarted(new DefaultTaskStartedInfo(TaskKind.Macro, macro.getName(), 0));
                }
                synchronized (macro) {
                    info = macro.applyTo(ui, node, posInOcc, ptl);
                }
            } catch (Exception e) {
                throw new RuntimeException("Macro caused an exception: " + e.getMessage(), e);
            } finally {
                if (ptl != null) {
                    ptl.taskFinished(info);
                }
                autoModeThread = null;
                fireAutoModeStopped(new ProofEvent(proof));
            }
        }
    }
}
