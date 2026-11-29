/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

/**
 * Allowed growth of proof-statistics values relative to the baseline.
 *
 * @param perProofRelative relative allowance for one proof
 * @param perProofAbsolute absolute allowance for one proof, used when larger than the relative
 *        allowance
 * @param totalRelative relative allowance for the suite total
 */
public record GateTolerance(double perProofRelative, long perProofAbsolute,
        double totalRelative) {
    /** The default tolerances used by the CI gate. */
    public static final GateTolerance DEFAULT = new GateTolerance(0.01, 20, 0.005);

    /**
     * @param baseline the reference value
     * @param current the current value
     * @return whether the current value exceeds the per-proof allowance
     */
    public boolean exceedsPerProof(long baseline, long current) {
        long slack =
            Math.max(perProofAbsolute, (long) Math.ceil(baseline * perProofRelative));
        return current > baseline + slack;
    }

    /**
     * @param baselineTotal the reference suite total
     * @param currentTotal the current suite total
     * @return whether the current total exceeds the total allowance
     */
    public boolean exceedsTotal(long baselineTotal, long currentTotal) {
        long allowed = (long) Math.ceil(baselineTotal * (1.0 + totalRelative));
        return currentTotal > allowed;
    }
}
