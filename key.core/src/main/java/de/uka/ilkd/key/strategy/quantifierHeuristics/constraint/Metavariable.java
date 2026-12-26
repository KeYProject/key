/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics.constraint;

import java.util.Objects;

import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.op.JAbstractSortedOperator;

import org.key_project.logic.Name;
import org.key_project.logic.Named;
import org.key_project.logic.TerminalSyntaxElement;
import org.key_project.logic.sort.Sort;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A placeholder for a term that the unification of a trigger with a target determines. Two
 * metavariables are equal if they have the same name and sort and belong to the same side, the
 * trigger or the target.
 */
@NullMarked
public class Metavariable extends JAbstractSortedOperator
        implements Comparable<Metavariable>, TerminalSyntaxElement, Named {

    /** Whether this metavariable belongs to the target, the term that a trigger is unified with. */
    private final boolean inTarget;

    /**
     * Creates a metavariable of a trigger.
     *
     * @param name the name
     * @param sort the sort, not the sort of formulas
     */
    public Metavariable(Name name, Sort sort) {
        this(name, sort, false);
    }

    /**
     * Creates a metavariable.
     *
     * @param name the name
     * @param sort the sort, not the sort of formulas
     * @param inTarget whether it belongs to the target, not to the trigger
     */
    public Metavariable(Name name, Sort sort, boolean inTarget) {
        super(name, sort, true);
        if (sort == JavaDLTheory.FORMULA) {
            throw new RuntimeException("Attempt to create metavariable of type formula");
        }
        this.inTarget = inTarget;
    }

    @Override
    public String toString() {
        return name() + ":" + sort();
    }

    /**
     * Orders metavariables by name. Of two metavariables with the same name, the one of the trigger
     * is the smaller one.
     */
    @Override
    public int compareTo(Metavariable other) {
        int result = name().compareTo(other.name());
        if (result == 0) {
            result = Boolean.compare(inTarget, other.inTarget);
        }
        return result != 0 ? result : sort().name().compareTo(other.sort().name());
    }

    @Override
    public boolean equals(@Nullable Object o) {
        return o instanceof Metavariable other && name().equals(other.name())
                && inTarget == other.inTarget && sort() == other.sort();
    }

    @Override
    public int hashCode() {
        return Objects.hash(name(), inTarget, sort().name());
    }
}
