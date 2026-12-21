/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.util.Objects;

import de.uka.ilkd.key.proof.Goal;

import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

/**
 * The rule application for {@link de.uka.ilkd.key.java.ast.statement.GhostLabelStatement}.
 */
@NullMarked
public class GhostLabelBuiltInRuleApp extends AbstractBuiltInRuleApp<GhostLabelRule> {
    /**
     * @param rule the rule being applied
     * @param occurrence the position at which the rule is applied
     */
    public GhostLabelBuiltInRuleApp(GhostLabelRule rule, PosInOccurrence occurrence) {
        super(rule, Objects.requireNonNull(occurrence, "rule application needs a position"), null);
        if (rule == null) {
            throw new IllegalArgumentException(String.format(
                "can only create an application for GhostLabelRule, not for %s", rule));
        }
    }

    @Override
    public GhostLabelBuiltInRuleApp replacePos(PosInOccurrence newPos) {
        return new GhostLabelBuiltInRuleApp(rule(), newPos);
    }

    @Override
    public IBuiltInRuleApp setAssumesInsts(ImmutableList<PosInOccurrence> ifInsts) {
        setMutable(ifInsts);
        return this;
    }

    @Override
    public GhostLabelBuiltInRuleApp tryToInstantiate(Goal goal) {
        return this;
    }
}
