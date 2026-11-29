/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

/**
 * One row of a RunAllProofs statistics file.
 *
 * @param name the proof obligation name, normalized by
 *        {@link StatisticsKey#normalize(String)}
 * @param totalRuleApps total number of rule applications
 * @param nodes number of proof tree nodes
 * @param branches number of branches
 * @param overallTimeMillis overall wall-clock time
 * @param automodeTimeMillis time spent in automatic mode
 * @param memoryKb memory consumption after the proof
 * @param closed whether the proof was closed
 */
public record ProofStatistics(String name, long totalRuleApps, long nodes, long branches,
        long overallTimeMillis, long automodeTimeMillis, long memoryKb, boolean closed) {
}
