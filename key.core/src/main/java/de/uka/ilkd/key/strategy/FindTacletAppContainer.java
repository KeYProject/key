/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.util.Objects;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.NoPosTacletApp;

import org.key_project.logic.op.Modality;
import org.key_project.logic.op.Operator;
import org.key_project.prover.indexing.FormulaTag;
import org.key_project.prover.sequent.FormulaChangeInfo;
import org.key_project.prover.sequent.PIOPathIterator;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.RuleAppCost;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.IrrelevantTermLabelsProperty.IRRELEVANT_TERM_LABELS_PROPERTY;

/**
 * Instances of this class are immutable
 */
@NullMarked
public class FindTacletAppContainer extends TacletAppContainer {

    /**
     * The position of the rule app in two different representations: <code>positionTag</code>
     * denotes the concerned formula and survives modifications of the sequent and of parts of the
     * formula, and <code>applicationPosition</code> is the original position for which the rule app
     * was created
     */
    private final FormulaTag positionTag;
    private final PosInOccurrence applicationPosition;

    /**
     * Cache for {@link #getPosInOccurrence(Goal)}: the position re-targeted to the current
     * version of the formula. Rebuilding it on every query forces a fresh walk to the
     * (possibly deep) find position each time the subterm is accessed. The cache is only
     * an optimization, the container stays observably immutable.
     *
     * <p>
     * {@code volatile}: a container instance is shared across the sibling goals of a split
     * (the rule-app queue is copied by reference), so concurrently-owned goals may query it on
     * different worker threads. The recompute guard in {@link #getPosInOccurrence(Goal)} keeps the
     * returned value correct under any interleaving (a cached value that does not match the queried
     * formula is rebuilt), but {@code volatile} is still needed for safe publication of the cached
     * {@link PosInOccurrence} -- without it a reader could observe the reference before the
     * object's
     * fields are visible.
     */
    private volatile @Nullable PosInOccurrence currentPositionCache;

    /**
     * Creates a FindTacletAppContainer for applying a find taclet.
     *
     * @param app the taclet application
     * @param pio the position in occurrence
     * @param ageFreeCost the rule application cost without the goal-age term
     * @param cost the rule application cost (age-free cost plus the goal-age term)
     * @param goal the goal to apply the taclet on
     * @param age the age
     */
    FindTacletAppContainer(NoPosTacletApp app, PosInOccurrence pio,
            RuleAppCost ageFreeCost, boolean ageFreeCostIsRegular, RuleAppCost cost, Goal goal,
            long age) {
        super(app, ageFreeCost, ageFreeCostIsRegular, cost, age);
        applicationPosition = pio;

        // the message must stay lazy: it pretty-prints the whole position, and this constructor
        // runs for every candidate rule application (it cost more than the prover itself)
        final FormulaTag tag = goal.getFormulaTagManager().getTagForPos(pio.topLevel());
        if (tag == null) {
            throw new NullPointerException("No formula tag found for " + pio);
        }
        positionTag = tag;
    }

    /**
     * @return the original position for which this container was created (a stable key for the
     *         deterministic queue tie-break, see {@link RuleAppContainer#compareTo})
     */
    PosInOccurrence getApplicationPosition() {
        return applicationPosition;
    }


    /**
     * @return true iff the stored rule app is applicable for the given sequent, i.e. if the
     *         find-position does still exist (if-formulas are not considered)
     */
    @Override
    protected boolean isStillApplicable(Goal p_goal) {
        PosInOccurrence topPos =
            p_goal.getFormulaTagManager().getPosForTag(positionTag);
        return topPos != null && !subformulaOrPreceedingUpdateHasChanged(p_goal);
    }

    /**
     * {@inheritDoc} The find formula is unchanged iff the formula now carried by this container's
     * position tag is identity-equal to the one present when the container was created. (Terms are
     * immutable, so any rewrite -- including an independent sibling rewrite that {@link
     * #isStillApplicable} tolerates -- yields a fresh formula object.)
     */
    @Override
    protected boolean findFormulaUnchanged(Goal p_goal) {
        final PosInOccurrence cur = getPosInOccurrence(p_goal);
        return cur != null && cur.sequentFormula() == applicationPosition.sequentFormula();
    }


    /**
     * @return true iff a subformula that contains the find position stored by this object has been
     *         altered since the creation of this object or if a preceding update has changed
     */
    private boolean subformulaOrPreceedingUpdateHasChanged(Goal goal) {
        ImmutableList<FormulaChangeInfo> infoList =
            goal.getFormulaTagManager().getModifications(positionTag);

        while (!infoList.isEmpty()) {
            final FormulaChangeInfo info = infoList.head();
            infoList = infoList.tail();

            final SequentFormula newFormula = info.newFormula();
            if (newFormula == applicationPosition.sequentFormula()) {
                // then there were no relevant modifications since the creation
                // of the rule app object
                return false;
            }
            if (!independentSubformulas(info.positionOfModification(), newFormula)) {
                return true;
            }
        }

        return false;
    }


    /**
     * checks if the modification path and the position where this taclet application has been
     * matched again denote independent subformulas. The modification affects a formula
     * <code>F</code> if <code>F</code> is a subformula of the modified one or the modification took
     * part inside an update which may occur in the update prefix instantiation of the taclet
     * application
     *
     * @return true iff <code>applicationPosition</code> is in the scope of the position
     *         <code>p_pos</code> (the formulas are not compared, only the positions within the
     *         formulas) and no indirect relationship exists which is established by a modification
     *         that occurred inside an update
     */
    private boolean independentSubformulas(PosInOccurrence changePos,
            SequentFormula newFormula) {
        final PIOPathIterator changePIO = changePos.iterator();
        final PIOPathIterator appPIO = applicationPosition.iterator();

        while (true) {
            final int changeIndex = changePIO.next();
            final int appIndex = appPIO.next();

            if (appIndex == -1) {
                return false;
            }

            if (changeIndex == -1) {
                final JTerm beforeChangeTerm =
                    Objects.requireNonNull((JTerm) changePIO.getSubTerm(),
                        "no subterm at the change position");
                final Operator beforeChangeOp = beforeChangeTerm.op();

                // special case: a taclet application is not affected by changes
                // to a preceding program, as long as the post-condition of the
                // program does not change. this is a pretty common situation
                // during symbolic program execution; also consider
                // <code>TermTacletAppIndex.updateCompleteRebuild</code>
                if (beforeChangeOp instanceof Modality beforeChangeMod) {
                    final PosInOccurrence afterChangePos =
                        changePos.replaceSequentFormula(newFormula);
                    final JTerm afterChangeTerm = (JTerm) afterChangePos.subTerm();
                    if (afterChangeTerm.op() instanceof Modality afterChangeMod) {
                        return beforeChangeMod.kind() == afterChangeMod.kind()
                                && beforeChangeTerm.sub(0)
                                        .equalsModProperty(afterChangeTerm.sub(0),
                                            IRRELEVANT_TERM_LABELS_PROPERTY);
                    } else {
                        return false;
                    }
                }

                return false;
            }

            if (changeIndex != appIndex) {
                // in case a change within an update occurred, also (some)
                // taclets within the update target expression have to be
                // invalidated
                final var modOp = Objects.requireNonNull(changePIO.getSubTerm(),
                    "no subterm at the modification position").op();

                return !(modOp instanceof UpdateApplication
                        && appIndex == UpdateApplication.targetPos() && updateContextIsRecorded());
            }
        }
    }

    /**
     * @return <code>true</code> iff the update context (updates above the application position) is
     *         relevant and stored for this taclet app. In this case, the taclet app has to be
     *         discarded as soon as the update context changes
     */
    private boolean updateContextIsRecorded() {
        return !getTacletApp().instantiations().getUpdateContext().isEmpty();
    }

    /**
     * @return non-null for FindTaclets
     */
    @Override
    protected PosInOccurrence getPosInOccurrence(Goal p_goal) {
        final PosInOccurrence topPos = Objects.requireNonNull(
            p_goal.getFormulaTagManager().getPosForTag(positionTag),
            "no position found for the stored formula tag");
        PosInOccurrence cached = currentPositionCache;
        if (cached == null || cached.sequentFormula() != topPos.sequentFormula()) {
            cached = applicationPosition.replaceSequentFormula(topPos.sequentFormula());
            currentPositionCache = cached;
        }
        return cached;
    }

}
