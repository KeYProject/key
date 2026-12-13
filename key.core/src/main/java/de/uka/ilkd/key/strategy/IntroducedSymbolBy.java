/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import java.util.Objects;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.rule.TacletApp;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.ITacletApp;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.feature.BinaryTacletAppFeature;
import org.key_project.prover.strategy.costbased.feature.Feature;
import org.key_project.prover.strategy.costbased.termProjection.ProjectionToTerm;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;

public class IntroducedSymbolBy extends BinaryTacletAppFeature {
    private final Name ruleSetName;
    private final Name schemaVar;
    private final ProjectionToTerm term;

    public static Feature create(ProjectionToTerm termWithTopLevelOpToCheck,
            String ruleSetName,
            String schemaVar) {
        return new IntroducedSymbolBy(termWithTopLevelOpToCheck, new Name(ruleSetName),
            new Name(schemaVar));
    }

    protected IntroducedSymbolBy(ProjectionToTerm termWithTopLevelOpToCheck, Name ruleSetName,
            Name schemaVar) {
        this.term = termWithTopLevelOpToCheck;
        this.ruleSetName = ruleSetName;
        this.schemaVar = schemaVar;
    }

    @Override
    protected boolean filter(@MonotonicNonNull ITacletApp app, PosInOccurrence pos,
            ProofGoal<?> p_goal,
            MutableState mState) {
        final Goal goal = (Goal) p_goal;
        final Node root = goal.proof().root();

        Node n = goal.node();
        while (n != root) {
            final RuleApp ra = n.getAppliedRuleApp();
            if (ra instanceof TacletApp ta) {
                if (ta.taclet().getRuleSets().contains(new RuleSet(ruleSetName))) {
                    final Object svInstValue = ta.instantiations().lookupValue(schemaVar);
                    if (svInstValue instanceof JTerm svInstAsTerm) {
                        final Term introducedTerm =
                            Objects.requireNonNull(term.toTerm(app, pos, goal, mState));
                        return introducedTerm.op() == svInstAsTerm.op();
                    }
                }
            }
            n = Objects.requireNonNull(n.parent());
        }
        return false;
    }
}
