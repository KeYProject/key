/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.constraint;

import java.util.Objects;
import java.util.concurrent.atomic.AtomicInteger;

import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.op.JAbstractSortedOperator;

import org.key_project.logic.Name;
import org.key_project.logic.Named;
import org.key_project.logic.TerminalSyntaxElement;
import org.key_project.logic.sort.Sort;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public final class Metavariable extends JAbstractSortedOperator
        implements Comparable<Metavariable>, TerminalSyntaxElement, Named {

    // Used to define an alternative order of all existing metavariables. Atomic so that serials
    // stay unique when metavariables are created concurrently (the previous `synchronized` method
    // guarded only the per-instance monitor, not this shared static counter).
    private static final AtomicInteger maxSerial = new AtomicInteger(0);
    private final int serial;

    private final boolean isTemporaryVariable;

    private Metavariable(Name name, Sort sort, boolean isTemporaryVariable) {
        super(name, sort, true);
        if (sort == JavaDLTheory.FORMULA) {
            throw new RuntimeException("Attempt to create metavariable of type formula");
        }
        this.isTemporaryVariable = isTemporaryVariable;
        this.serial = maxSerial.getAndIncrement();
        // assert false : "metavariables are disabled";
    }

    public Metavariable(Name name, Sort sort) {
        this(name, sort, false);
    }

    @Override
    public String toString() {
        return name() + ":" + sort();
    }

    @Override
    public int compareTo(Metavariable p_mr) {
        if (p_mr == this) {
            return 0;
        }
        if (p_mr == null) {
            throw new NullPointerException();
        }

        // temporary variables are the greatest ones
        if (isTemporaryVariable()) {
            if (!p_mr.isTemporaryVariable()) {
                return 1;
            }
        } else {
            if (p_mr.isTemporaryVariable()) {
                return -1;
            }
        }

        int t = name().toString().compareTo(p_mr.name().toString());
        if (t == 0) {
            return serial < p_mr.serial ? -1 : 1;
        }
        return t;
    }

    @Override
    public boolean equals(@Nullable Object o) {
        if (!(o instanceof Metavariable)) {
            return false;
        }
        return compareTo((Metavariable) o) == 0;
    }

    @Override
    public int hashCode() {
        return Objects.hash(name().toString(), isTemporaryVariable);
    }

    /**
     * @return Returns the isTemporaryVariable.
     */
    public boolean isTemporaryVariable() {
        return isTemporaryVariable;
    }
}
