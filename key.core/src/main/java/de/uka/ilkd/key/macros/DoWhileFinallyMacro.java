/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.macros;

import de.uka.ilkd.key.control.UserInterfaceControl;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;

import org.key_project.prover.engine.ProverTaskListener;
import org.key_project.prover.engine.TaskStartedInfo.TaskKind;
import org.key_project.prover.engine.impl.DefaultTaskStartedInfo;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The abstract class DoWhileFinallyMacro can be used to create compound macros which apply the
 * macro given by {@link #getProofMacro()} as long the given bound of steps is not reached yet, the
 * condition given by {@link #getCondition()} holds, and the macro is applicable. When this becomes
 * false and the step bound is not reached yet, the macro given by {@link #getAltProofMacro()} is
 * applied.
 *
 * @author Michael Kirsten
 */
@NullMarked
public abstract class DoWhileFinallyMacro extends AbstractProofMacro {

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.gui.macros.ProofMacro#getName()
     */
    @Override
    public String getName() {
        return "Apply macro as long as condition is met, then apply other macro";
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.gui.macros.ProofMacro#getDescription()
     */
    @Override
    public String getDescription() {
        return "Applies specificed macro as long as specified condition is met"
            + "with no more rule applications than specified. If the"
            + "macro is not applicable anymore and the maximum steps"
            + "are not reached yet, then apply other macro once.";
    }

    @Override
    public boolean canApplyTo(Proof proof, ImmutableList<Goal> goals,
            @Nullable PosInOccurrence posInOcc) {
        if (getCondition()) {
            return getProofMacro().canApplyTo(proof, goals, posInOcc);
        } else {
            return getAltProofMacro().canApplyTo(proof, goals, posInOcc);
        }
    }

    /**
     * The finished info of a wrapped macro may carry no proof; by construction of
     * {@link ProofMacroFinishedInfo}, this happens exactly when the macro finished on an empty
     * goal list (no open goals remain). In that state the while/finally restructure below
     * terminates via {@link ProofMacro#canApplyTo}, whose implementations in this macro family
     * decide on the goal list first and thus never dereference the absent proof; the assignment
     * of the (nullable) proof of the wrapped info to the non-null parameter is suppressed with a
     * scoped key.
     */
    @SuppressWarnings({ "NullAway", "nullness:assignment.type.incompatible" })
    @Override
    public ProofMacroFinishedInfo applyTo(UserInterfaceControl uic, Proof proof,
            ImmutableList<Goal> goals, @Nullable PosInOccurrence posInOcc,
            @Nullable ProverTaskListener listener)
            throws Exception {
        ProofMacroFinishedInfo info = new ProofMacroFinishedInfo(this, goals);
        int steps = getMaxSteps(proof);
        final ProofMacro macro = getProofMacro();
        while (steps > 0 && getCondition() && macro.canApplyTo(proof, goals, posInOcc)) {
            final ProverTaskListener pml = new ProofMacroListener(getName(), listener);
            pml.taskStarted(new DefaultTaskStartedInfo(TaskKind.Macro, macro.getName(), 0));
            synchronized (macro) {
                // wait for macro to terminate
                info = macro.applyTo(uic, proof, goals, posInOcc, pml);
            }
            pml.taskFinished(info);
            steps -= info.getAppliedRules();
            info = new ProofMacroFinishedInfo(this, info);
            goals = info.getGoals();
            proof = (Proof) info.getProof();
            posInOcc = null;
        }
        final ProofMacro altMacro = getAltProofMacro();
        if (steps > 0 && altMacro.canApplyTo(proof, goals, posInOcc)) {
            final ProverTaskListener pml = new ProofMacroListener(getName(), listener);
            pml.taskStarted(new DefaultTaskStartedInfo(TaskKind.Macro, altMacro.getName(), 0));
            info = altMacro.applyTo(uic, proof, goals, posInOcc, pml);
            synchronized (altMacro) {
                // wait for macro to terminate
                info = new ProofMacroFinishedInfo(this, info);
            }
            pml.taskFinished(info);
        }
        return info;
    }

    /**
     * Gets the proof macro.
     *
     * @return the proofMacro.
     */
    protected abstract ProofMacro getProofMacro();

    /**
     * Gets the alternative proof macro for the else-branch.
     *
     * @return the proofMacro.
     */
    protected abstract ProofMacro getAltProofMacro();

    protected abstract boolean getCondition();
}
