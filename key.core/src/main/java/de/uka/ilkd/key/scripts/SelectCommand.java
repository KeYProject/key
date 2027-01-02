/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.LinkedList;
import java.util.Optional;
import java.util.function.Function;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.scripts.meta.Documentation;
import de.uka.ilkd.key.scripts.meta.InjectionException;
import de.uka.ilkd.key.scripts.meta.Option;
import de.uka.ilkd.key.scripts.meta.ValueInjector;

import org.key_project.logic.Term;
import org.key_project.prover.sequent.Semisequent;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;

/**
 * The SelectCommand selects a goal in the current proof. See documentation of {@link Parameters}
 * for more information.
 */
public class SelectCommand extends AbstractCommand {
    public SelectCommand() {
        super(Parameters.class);
    }

    @Override
    public void execute(ScriptCommandAst params) throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), params);

        Goal g;
        if (args.number != null && args.formula == null && args.branch == null) {
            ImmutableList<Goal> goals = state.getProof().openEnabledGoals();

            if (args.number >= 0) {
                g = goals.get(args.number);
            } else {
                g = goals.get(goals.size() + args.number);
            }
        } else if (args.formula != null && args.number == null && args.branch == null) {
            g = findGoalWith(args.formula, state.getProof());
        } else if (args.branch != null && args.formula == null && args.number == null) {
            g = findGoalWith(args.branch, state.getProof());
        } else {
            throw new ScriptException(
                "Exactly one of 'formula', 'branch' or 'number' are required");
        }

        state.setGoal(g);
    }

    private Goal findGoalWith(String branchTitle, Proof proof) throws ScriptException {
        return findGoalWith(node -> Optional.ofNullable(node.getNodeInfo().getBranchLabel())
                .orElse("").equals(branchTitle),
            node -> getFirstSubtreeGoal(node, proof), proof);
    }

    private static Goal getFirstSubtreeGoal(Node node, Proof proof) {
        // depth-first search with an explicit stack: proof trees after automatic
        // runs are far too deep for a recursive traversal (see the taclet proofs
        // in tacletProofs/comprehensions).
        Deque<Node> worklist = new ArrayDeque<>();
        worklist.push(node);
        while (!worklist.isEmpty()) {
            Node current = worklist.pop();
            if (current.leaf()) {
                Goal goal = EngineState.getGoal(proof.openGoals(), current);
                if (goal != null) {
                    return goal;
                }
            }
            for (int i = current.childrenCount() - 1; i >= 0; i--) {
                worklist.push(current.child(i));
            }
        }
        return null;
    }

    private Goal findGoalWith(JTerm formula, Proof proof) throws ScriptException {
        return findGoalWith(node -> node.leaf() && contains(node.sequent(), formula),
            node -> EngineState.getGoal(proof.openGoals(), node), proof);
    }

    private Goal findGoalWith(Function<Node, Boolean> filter, Function<Node, Goal> goalRetriever,
            Proof proof) throws ScriptException {
        Deque<Node> choices = new LinkedList<>();
        Node node = proof.root();

        while (node != null) {
            assert !node.isClosed();
            int childCount = node.childrenCount();

            if (filter.apply(node)) {
                final Goal g = goalRetriever.apply(node);
                if (g.isAutomatic()) {
                    return g;
                }
            }

            switch (childCount) {
                case 0 -> node = choices.pollLast();
                case 1 -> node = node.child(0);
                default -> {
                    Node next = null;
                    for (int i = 0; i < childCount; i++) {
                        Node child = node.child(i);
                        if (!child.isClosed()) {
                            if (next == null) {
                                next = child;
                            } else {
                                choices.add(child);
                            }
                        }
                    }
                    assert next != null;
                    node = next;
                }
            }
        }

        throw new ScriptException("There is no such goal");
    }

    private boolean contains(Sequent seq, JTerm formula) {
        return contains(seq.antecedent(), formula) || contains(seq.succedent(), formula);
    }

    private boolean contains(Semisequent semiseq, JTerm formula) {
        for (SequentFormula sf : semiseq.asList()) {
            Term term = sf.formula();
            if (RENAMING_TERM_PROPERTY.equalsModThisProperty(term, formula)) {
                return true;
            }
        }
        return false;
    }

    @Override
    public String getName() {
        return "select";
    }

    @Documentation(category = "Control", value = """
            The select command selects a goal in the current proof.
            Exactly one of the parameters must be given.
            The next command will then continue on the selected goal.

            #### Examples:
            - `select formula: (x > 0)`
            - `select number: -2`
            - `select branch: "Loop Invariant"`
            """)
    public static class Parameters implements ValueInjector.VerifyableParameters {
        /** A formula defining the goal to select */
        @Documentation("A formula defining the goal to select. May contain placeholder symbols. If there is a formula "
            +
            "matching the given formula in multiple goals, the first one is selected.")
        @Option(value = "formula")
        public @Nullable JTerm formula;

        /**
         * The number of the goal to select, starts with 0. Negative indices are also allowed: -1 is
         * the last goal, -2 the second-to-last, etc.
         */
        @Documentation("The number of the goal to select, starts with 0. Negative indices are also allowed: -1 is "
            +
            "the last goal, -2 the second-to-last, etc.")
        @Option(value = "number")
        public @Nullable Integer number;

        /** The name of the branch to select */
        @Documentation("The name of the branch to select. If there are multiple branches with the same name, "
            +
            "the first one is selected.")
        @Option(value = "branch")
        public @Nullable String branch;

        @Override
        public void verifyParameters() throws IllegalArgumentException, InjectionException {
            int cnt = 0;
            if (formula != null)
                cnt++;
            if (number != null)
                cnt++;
            if (branch != null)
                cnt++;
            if (cnt != 1) {
                throw new InjectionException(
                    "Exactly one of 'formula', 'branch' or 'number' are required");
            }
        }
    }
}
