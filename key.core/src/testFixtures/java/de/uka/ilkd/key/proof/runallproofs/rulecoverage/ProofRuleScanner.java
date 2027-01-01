/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.util.Iterator;
import java.util.Map;
import java.util.TreeMap;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.rule.OneStepSimplifierRuleApp;

import org.key_project.prover.rules.RuleApp;

import org.jspecify.annotations.NullMarked;

/** Scans a proof tree and counts the applied rules by their stable {@link RuleId} key. */
@NullMarked
public final class ProofRuleScanner {
    private ProofRuleScanner() {
    }

    /**
     * Counts all rules applied in the proof tree, including rules recorded in a
     * OneStepSimplifier protocol.
     *
     * @param proof the finished proof
     * @return sorted map from rule key to number of applications
     */
    public static Map<String, Integer> countAppliedRules(Proof proof) {
        Map<String, Integer> counts = new TreeMap<>();
        Node root = proof.root();
        if (root == null) {
            return counts;
        }
        Services services = proof.getServices();
        Iterator<Node> it = root.subtreeIterator();
        while (it.hasNext()) {
            Node node = it.next();
            RuleApp app = node.getAppliedRuleApp();
            if (app == null) {
                continue;
            }
            count(counts, app, services);
            if (app instanceof OneStepSimplifierRuleApp oss) {
                OneStepSimplifier.Protocol protocol = oss.getProtocol();
                if (protocol != null) {
                    for (RuleApp entry : protocol) {
                        if (entry != null) {
                            count(counts, entry, services);
                        }
                    }
                }
            }
        }
        return counts;
    }

    private static void count(Map<String, Integer> counts, RuleApp app, Services services) {
        org.key_project.prover.rules.Rule rule = app.rule();
        RuleId id = rule instanceof de.uka.ilkd.key.rule.Rule keyRule
                ? RuleId.of(keyRule, services)
                : RuleId.builtIn(rule.name().toString());
        counts.merge(id.key(), 1, Integer::sum);
    }
}
