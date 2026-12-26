/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.IfThenElse;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.LightweightSyntacticalReplaceVisitor;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.tacletbuilder.RewriteTacletGoalTemplate;

import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Semisequent;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.feature.VolatileCost;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;

/**
 * Returns zero cost if the taclet replaces its find term by a conditional term whose condition
 * is known to hold in the sequent. Returns infinite cost otherwise.
 *
 * <p>
 * The feature is meant for taclets of the form
 * {@code \find(t) \replacewith(\if(c) \then(t1) \else(t))}. Such a taclet is matched by its find
 * term alone, while a taclet with the condition in its {@code \assumes} part is matched against
 * the formulas of the sequent as well. The condition is built from conjunctions, disjunctions
 * and literals. A literal is known to hold if it is a formula of the antecedent, or the negation
 * of a formula of the succedent. The rules {@code replace_known_left} and
 * {@code replace_known_right} then rewrite the condition to true.
 * </p>
 *
 * <p>
 * The feature returns zero cost for an application whose {@code \assumes} part is not matched
 * yet: the schema variables of the condition may not be instantiated then. The cost is computed
 * again once the {@code \assumes} part is matched.
 * </p>
 */
// The result depends on the formulas of the sequent.
@VolatileCost
@NullMarked
public final class ReplacewithConditionKnownFeature extends BinaryTacletAppFeature {
    public static final Feature INSTANCE = new ReplacewithConditionKnownFeature();

    private ReplacewithConditionKnownFeature() {}

    @Override
    protected boolean filter(ITacletApp app, PosInOccurrence pos, ProofGoal<?> p_goal,
            MutableState mState) {
        final JTerm condition = conditionOfReplacewith(app.taclet());
        if (condition == null) {
            return false;
        }
        if (!app.assumesInstantionsComplete()) {
            return true;
        }
        final Goal goal = (Goal) p_goal;
        return isKnown(condition, (SVInstantiations) app.instantiations(), goal.sequent(),
            goal.proof().getServices());
    }

    /**
     * Returns the condition of the conditional term that the taclet replaces its find term by,
     * or {@code null} if the taclet does not have exactly one such replacewith part.
     */
    private static @Nullable JTerm conditionOfReplacewith(Taclet taclet) {
        JTerm condition = null;
        for (TacletGoalTemplate template : taclet.goalTemplates()) {
            if (condition != null || !(template instanceof RewriteTacletGoalTemplate rewrite)
                    || rewrite.replaceWith().op() != IfThenElse.IF_THEN_ELSE) {
                return null;
            }
            condition = rewrite.replaceWith().sub(0);
        }
        return condition;
    }

    /**
     * Returns true if the instance of the schematic condition is known to hold in the sequent.
     */
    private static boolean isKnown(JTerm condition, SVInstantiations instantiations,
            Sequent sequent, Services services) {
        if (condition.op() == Junctor.AND) {
            return isKnown(condition.sub(0), instantiations, sequent, services)
                    && isKnown(condition.sub(1), instantiations, sequent, services);
        }
        if (condition.op() == Junctor.OR) {
            return isKnown(condition.sub(0), instantiations, sequent, services)
                    || isKnown(condition.sub(1), instantiations, sequent, services);
        }
        if (condition.op() == Junctor.NOT) {
            return contains(sequent.succedent(),
                instantiate(condition.sub(0), instantiations, services));
        }
        return contains(sequent.antecedent(), instantiate(condition, instantiations, services));
    }

    /** Returns the instance of a schematic term. */
    private static JTerm instantiate(JTerm schematic, SVInstantiations instantiations,
            Services services) {
        final LightweightSyntacticalReplaceVisitor visitor =
            new LightweightSyntacticalReplaceVisitor(instantiations, services);
        schematic.execPostOrder(visitor);
        return visitor.getTerm();
    }

    /** Returns true if the formula is a formula of the semisequent. */
    private static boolean contains(Semisequent semisequent, JTerm formula) {
        for (SequentFormula sequentFormula : semisequent) {
            if (RENAMING_TERM_PROPERTY.equalsModThisProperty(sequentFormula.formula(), formula)) {
                return true;
            }
        }
        return false;
    }
}
