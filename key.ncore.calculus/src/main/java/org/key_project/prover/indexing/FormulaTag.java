/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.prover.indexing;

import java.util.concurrent.atomic.AtomicInteger;

/**
 * Class whose instances represent tags to identify the formulas of sequents persistently, i.e. a
 * tag does not become invalid when a formula is modified by a rule application. Tags are managed by
 * the class FormulaTagManager for each Node
 */
final public class FormulaTag {

    static final AtomicInteger counter = new AtomicInteger(0);
    final int i;

    public FormulaTag() {
        i = counter.getAndIncrement();
    }

    public String toString() {
        return String.valueOf(i);
    }

}
