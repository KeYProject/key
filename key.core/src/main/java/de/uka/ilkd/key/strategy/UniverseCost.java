/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import org.key_project.prover.strategy.costbased.CostBand;

/// Costs of the rules of the universe type system, used by [UniverseStrategy].
final class UniverseCost {
    private UniverseCost() {}

    /// Cost offset of a symbolic execution rule that reads an ownership modifier
    /// (`simplify_prog_universe`). The offset is negative. The rule is therefore applied
    /// before its standard counterpart.
    static final long PREFER_TO_STANDARD_RULE = CostBand.PREFER.value();

    /// Add the ownership of the value of an annotated field (`universe_field_ownership`).
    /// The facts are needed to simplify heap terms. They are therefore added before a proof
    /// splits.
    static final long FIELD_OWNERSHIP = CostBand.ENLARGE.value();

    /// Add a derived ownership fact (`universe_saturate`).
    static final long SATURATE = CostBand.ENLARGE.value();

    /// Add a derived ownership fact that is rarely needed (`universe_saturate_lazy`).
    static final long SATURATE_LAZY = 100;

    /// Add that two objects are different (`universe_disequality`). The cost is that of a
    /// rewrite step, because the rule set replaces rules that rewrote the equation.
    static final long DISEQUALITY = CostBand.REWRITE.value();

    /// Replace a select term on a heap by the select term on an earlier heap
    /// (`universe_dismiss_select`). The cost is that of a simplification step.
    static final long DISMISS_SELECT = CostBand.SIMPLIFY.value();

    /// Replace a select term on a heap by a case distinction on the created objects
    /// (`universe_simplify_select`). The rule enlarges the term.
    static final long SIMPLIFY_SELECT = CostBand.ENLARGE.value();

    /// Cost offset of a dependency contract application whose frame condition follows from
    /// ownership. The offset is added to the cost the Java strategy binds to the rule. The
    /// contract replaces an observer on a later heap by the observer on an earlier heap. With
    /// the offset it is applied before the rules that enlarge the sequent, so before class
    /// axioms unfold invariants and before a proof splits.
    static final long FRAMED_DEPENDENCY_CONTRACT_OFFSET = CostBand.SOLVE.value();
}
