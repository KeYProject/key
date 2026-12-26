/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.proof;

import java.util.Map;
import java.util.Objects;
import java.util.WeakHashMap;

import de.uka.ilkd.key.logic.OpCollectorJavaBlock;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofEvent;
import de.uka.ilkd.key.proof.RuleAppListener;

import org.key_project.prover.rules.RuleApp;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Tracks which rule application introduced each {@link LocationVariable} in a proof.
 * Currently only checks for {@code ifElseUnfold} rules.
 *
 * @author Arne Keller
 */
@NullMarked
public class LocationVariableTracker implements RuleAppListener {
    /**
     * The "origin" of the variables. Used to indicate which
     * {@link de.uka.ilkd.key.rule.TacletApp} created a new program variable.
     */
    private final Map<LocationVariable, RuleApp> createdBy =
        new WeakHashMap<>();

    /**
     * Register a new tracker on the provided proof.
     *
     * @param proof proof to track
     */
    public static void handleProofLoad(Proof proof) {
        if (proof.lookup(LocationVariableTracker.class) != null) {
            return;
        }
        LocationVariableTracker self = new LocationVariableTracker();
        proof.register(self, LocationVariableTracker.class);
        proof.addRuleAppListener(self);
    }

    /**
     * @param locationVariable some location variable
     * @return the rule app that created it, or null
     */
    public @Nullable RuleApp getCreatedBy(LocationVariable locationVariable) {
        return createdBy.get(locationVariable);
    }

    @Override
    public void ruleApplied(ProofEvent e) {
        var rai = Objects.requireNonNull(e.getRuleAppInfo(), "rule app info");
        if (rai.getRuleApp().rule().displayName().equals("ifElseUnfold")) {
            rai.getReplacementNodes().forEach(x -> {
                var it = x.getNodeChanges();
                while (it.hasNext()) {
                    var change = it.next();
                    var sf = change.getPos().sequentFormula();
                    var collect = new OpCollectorJavaBlock();
                    sf.formula().execPreOrder(collect);
                    for (var op : collect.ops()) {
                        if (!(op instanceof LocationVariable) || createdBy.containsKey(op)) {
                            continue;
                        }
                        createdBy.put((LocationVariable) op, rai.getRuleApp());
                    }
                }
            });
        }
    }
}
