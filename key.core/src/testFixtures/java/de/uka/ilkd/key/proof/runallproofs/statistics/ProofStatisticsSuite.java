/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.statistics;

/**
 * The RunAllProofs suites covered by the proof-statistics gate.
 */
public enum ProofStatisticsSuite {
    /** The functional JavaDL collection in {@code key.core}. */
    FUNCTIONAL("functional", "runStatistics.csv"),
    /** The information-flow collection in {@code key.core.infflow}. */
    INFFLOW("infflow", "runStatistics_infflow.csv"),
    /** The well-definedness collection in {@code key.core.wd}. */
    WD("wd", "runStatistics_wd.csv"),
    /** The 2-worker multi-core smoke collection in {@code key.core}. */
    MT2W("mt2w", "runStatisticsMt.csv"),
    /** The 4-worker multi-core splitting collection in {@code key.core}. */
    MT4W("mt4w", "runStatisticsMt4w.csv");

    private final String id;
    private final String filePattern;

    ProofStatisticsSuite(String id, String filePattern) {
        this.id = id;
        this.filePattern = filePattern;
    }

    /**
     * @return the suite name used in the baseline and reports
     */
    public String id() {
        return id;
    }

    /**
     * @return the statistics file name written by the suite
     */
    public String filePattern() {
        return filePattern;
    }

    /**
     * @param id the suite name
     * @return the matching suite
     * @throws IllegalArgumentException if the name is unknown
     */
    public static ProofStatisticsSuite fromId(String id) {
        for (ProofStatisticsSuite suite : values()) {
            if (suite.id.equals(id)) {
                return suite;
            }
        }
        throw new IllegalArgumentException("unknown proof-statistics suite: " + id);
    }
}
