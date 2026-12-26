/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.prover.impl;

import java.util.Iterator;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofTreeAdapter;
import de.uka.ilkd.key.proof.ProofTreeEvent;

import org.key_project.prover.engine.GoalChooser;
import org.key_project.prover.proof.ProofObject;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;


/**
 * Helper class for managing a list of goals on which rules are applied. The class provides methods
 * for removing a goal, and for updating the internal data structures after a rule has been applied.
 */
public class DefaultGoalChooser implements GoalChooser<Goal> {

    /** the proof that is worked with */
    protected @Nullable Proof proof;

    /** list of goals on which the strategy should be applied */
    protected ImmutableList<Goal> goalList;

    /** part of goalList that should be worked on next */
    protected ImmutableList<Goal> nextGoals;

    /** true iff all goals have satisfiable constraints */
    protected boolean allGoalsSatisfiable = false;

    /**
     * Subset of the goals to which currently taclets are applied. First this is the list of goals
     * with unsatisfiable constraints, later this is a subset of the goals having inconsistent
     * constraints
     */
    protected ImmutableList<Goal> selectedList;

    protected @Nullable Node currentSubtreeRoot = null;

    public DefaultGoalChooser() {
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void init(@Nullable ProofObject<Goal> p_proof, @Nullable ImmutableList<Goal> p_goals) {
        final Proof newProof = (Proof) p_proof;
        if (newProof == null && !(p_goals == null || p_goals.isEmpty())) {
            throw new RuntimeException("A not existing proof has goals. This makes no sense.");
        }
        allGoalsSatisfiable = p_goals == null || p_goals.isEmpty();
        currentSubtreeRoot = null;
        if (newProof != proof) {
            if (proof != null) {
                proof.removeProofTreeListener(proofTreeListener);
            }
            if (newProof != null) {
                newProof.addProofTreeListener(proofTreeListener);
            }
        }
        proof = newProof;
        setupGoals(java.util.Objects.requireNonNull(p_goals));
    }

    protected void setupGoals(ImmutableList<Goal> p_goals) {
        goalList = ImmutableList.nil();
        selectedList = ImmutableList.nil();
        nextGoals = ImmutableList.nil();

        if (allGoalsSatisfiable) {
            goalList = p_goals;
            if (currentSubtreeRoot != null) {
                findMinimalSubtree(currentSubtreeRoot);
            }
        } else {

            for (final Goal goal : p_goals) {
                selectedList = selectedList.prepend(goal);
            }

            allGoalsSatisfiable = selectedList.isEmpty();

            if (allGoalsSatisfiable) {
                findMinimalSubtreeBelow(proof.root());
            }
        }
    }

    private final ProofTreeObserver proofTreeListener = new ProofTreeObserver();

    /** Important when a proof is pruned */
    class ProofTreeObserver extends ProofTreeAdapter {
        /**
         * The proof tree has been pruned under the node mentioned in the ProofTreeEvent. In other
         * words, that node should no longer have any children now. Any nodes that were not
         * descendants of that node are unaffected.
         */
        @Override
        @SuppressWarnings({ "dereference.of.nullable", "NullAway",
            "argument.type.incompatible" })
        public void proofPruned(ProofTreeEvent e) {
            currentSubtreeRoot = e.getNode();
            setupGoals(proof.getSubtreeGoals(proof.root()));
        }
    }


    protected int nextGoalCounter = 0;

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.proof.IGoalChooser#getNextGoal()
     */
    public @Nullable Goal getNextGoal() {
        Goal result;

        if (allGoalsSatisfiable) {
            if (nextGoals.isEmpty()) {
                nextGoals = selectedList;
            }

            if (nextGoals.isEmpty()) {
                result = null;
            } else {
                result = nextGoals.head();
                nextGoals = nextGoals.tail();
            }
        } else {
            ++nextGoalCounter;
            if (nextGoalCounter % 100 == 0) {
                selectedList = rotateList(selectedList);
            }

            result = selectedList.isEmpty() ? null : selectedList.head();
        }

        return result;
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.proof.IGoalChooser#removeGoal(de.uka.ilkd.key.proof.Goal)
     */
    public void removeGoal(@Nullable Goal goal) {
        selectedList = selectedList.removeAll(java.util.Objects.requireNonNull(goal));
        nextGoals = ImmutableList.nil();

        if (selectedList.isEmpty()) {
            setupGoals(goalList);
        }
    }


    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.proof.IGoalChooser#updateGoalList(de.uka.ilkd.key.proof.Node,
     * de.uka.ilkd.key.proof.IList<Goal>)
     */
    public void updateGoalList(@Nullable Goal goal, @NonNull ImmutableList<Goal> newGoals) {
        if (newGoals.isEmpty()) {
            // Goals (may) have been closed, remove them from the goal lists
            removeClosedGoals();
        } else {
            updateGoalListHelp(java.util.Objects.requireNonNull(goal), newGoals);
        }

        if (java.util.Objects.requireNonNull(proof).openGoals().isEmpty())
        // proof has been closed
        {
            nextGoals = selectedList = goalList = ImmutableList.nil();
        } else {
            if (selectedList.isEmpty()
                    || (currentSubtreeRoot != null && !isSatisfiableSubtree(currentSubtreeRoot))) {
                setupGoals(goalList.prepend(selectedList));
            }
        }
    }

    protected void updateGoalListHelp(Goal appliedGoal, ImmutableList<Goal> newGoals) {
        ImmutableList<Goal> prevGoalList = ImmutableList.nil();
        boolean newGoalsInserted = false;

        nextGoals = ImmutableList.nil();

        // Remove applied goal and goals contained within "newGoals"
        while (!selectedList.isEmpty()) {
            final Goal goal = selectedList.head();
            selectedList = selectedList.tail();

            if (appliedGoal == goal || newGoals.contains(goal)) {
                // continue taclet apps at the next goal in list
                nextGoals = selectedList;

                if (!newGoalsInserted) {
                    prevGoalList = insertNewGoals(newGoals, prevGoalList);
                    newGoalsInserted = true;
                }
            } else {
                prevGoalList = prevGoalList.prepend(goal);
            }
        }

        while (!prevGoalList.isEmpty()) {
            selectedList = selectedList.prepend(prevGoalList.head());
            prevGoalList = prevGoalList.tail();
        }
    }

    protected ImmutableList<Goal> insertNewGoals(ImmutableList<Goal> newGoals,
            ImmutableList<Goal> prevGoalList) {

        for (final Goal g : newGoals) {
            if (proof.openGoals().contains(g)) {
                if (!allGoalsSatisfiable) {
                    goalList = goalList.prepend(g);
                } else {
                    prevGoalList = prevGoalList.prepend(g);
                }
            }
        }
        return prevGoalList;
    }


    protected static ImmutableList<Goal> rotateList(ImmutableList<Goal> p_list) {
        if (p_list.isEmpty()) {
            return ImmutableList.nil();
        }

        return p_list.tail().append(p_list.head());
    }

    protected void removeClosedGoals() {
        boolean changed = false;
        Iterator<Goal> it = goalList.iterator();
        goalList = ImmutableList.nil();

        while (it.hasNext()) {
            final Goal goal = it.next();
            if (proof.openGoals().contains(goal))
            // order of goals is not relevant
            {
                goalList = goalList.prepend(goal);
            }
        }

        it = selectedList.iterator();
        ImmutableList<Goal> newList = ImmutableList.nil();

        while (it.hasNext()) {
            final Goal goal = it.next();
            if (proof.openGoals().contains(goal)) {
                if (!allGoalsSatisfiable) {
                    goalList = goalList.prepend(goal);
                    changed = true;
                } else {
                    newList = newList.prepend(goal);
                }
            } else {
                changed = true;
            }
        }

        if (changed) {
            nextGoals = ImmutableList.nil();

            // for "selectedList", order does matter
            it = newList.iterator();
            selectedList = ImmutableList.nil();
            while (it.hasNext()) {
                selectedList = selectedList.prepend(it.next());
            }
        }
    }

    /**
     * Search for a minimal subtree of the proof tree which is not closable (constraints of its
     * goals are inconsistent) below p_startNode
     * <p>
     * PRECONDITION: * !isSatisfiableSubtree ( p_startNode ) * all goals have satisfiable
     * constraints
     * </p>
     *
     * @return true iff a non-empty subtree was found
     */
    @SuppressWarnings({ "dereference.of.nullable", "NullAway" })
    protected boolean findMinimalSubtreeBelow(@NonNull Node p_startNode) {
        Node node = p_startNode;

        while (node.childrenCount() == 1) {
            node = node.child(0);
        }

        Iterator<Node> childrenIt = node.childrenIterator();

        while (childrenIt.hasNext()) {
            final Node child = childrenIt.next();

            if (isSatisfiableSubtree(child) && findMinimalSubtreeBelow(child)) {
                return true;
            }
        }

        currentSubtreeRoot = p_startNode;
        childrenIt = node.leavesIterator();

        while (childrenIt.hasNext()) {
            final Node child = childrenIt.next();
            final Goal goal = proof.getOpenGoal(child);

            if (goalList.contains(goal)) {
                selectedList = selectedList.prepend(goal);
                goalList = goalList.removeAll(goal);
            }
        }

        return !selectedList.isEmpty();

    }


    /**
     * Search for a minimal subtree of the proof tree which is not closable (constraints of its
     * goals are inconsistent) starting at p_startNode
     * <br/>
     * PRECONDITION: all goals have satisfiable constraints
     *
     * @param p_startNode the node from where to start the search
     */
    @SuppressWarnings({ "dereference.of.nullable", "NullAway",
        "assignment.type.incompatible", "argument.type.incompatible" })
    protected void findMinimalSubtree(@NonNull Node p_startNode) {
        while (!isSatisfiableSubtree(p_startNode)) {
            p_startNode = p_startNode.parent();
        }

        if (!findMinimalSubtreeBelow(p_startNode)) {
            findMinimalSubtreeBelow(proof.root());
        }
    }


    protected boolean isSatisfiableSubtree(@NonNull Node p_root) {
        return !p_root.isClosed();
    }

}
