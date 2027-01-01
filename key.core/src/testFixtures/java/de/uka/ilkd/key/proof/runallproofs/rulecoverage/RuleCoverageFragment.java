/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.util.Map;

import org.jspecify.annotations.NullMarked;

/**
 * Rule-coverage data recorded for a single proof.
 *
 * @param proofId unique identifier of the proof, including task and key file path
 * @param counts number of applications per rule key
 * @param universe all defined rules keyed by their rule key
 */
@NullMarked
public record RuleCoverageFragment(String proofId, Map<String, Integer> counts,
        Map<String, RuleDefinition> universe) {
}
