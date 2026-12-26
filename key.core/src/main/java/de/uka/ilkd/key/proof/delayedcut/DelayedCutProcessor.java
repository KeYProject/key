/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.delayedcut;

import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.SkolemTermSV;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.*;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.PosInTerm;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * <p>
 * This class is responsible for processing the delayed cut. The information about the cut is stored
 * in <code>DelayedCut</code>. For each cut a new object of this class must be created. The cutting
 * process consists of three steps:
 * </p>
 *
 * <ol>
 * <li>The proof tree is pruned to the node the process is applied on. For step 3 the tree is
 * stored.</li>
 * <li>The taclet 'cut' is applied on the resulting goal of step 1 using the formula F that is
 * specified when calling the constructor. (The formula is called decision predicate). In one goal
 * the decision predicate occurs in the antecedent and in the other in the succedent.</li>
 * <li>The pruned subtree is attached to one of both goals. Hence, there are two possible
 * modes:<br/>
 * <code>DECISION_PREDICATE_IN_ANTECEDENT</code>: The pruned subtree is attached to the goal having
 * F in its antecedent.<br/>
 * <code>DECISION_PREDICATE_IN_SUCCEDENT</code>: The pruned subtree is attached to the goal having F
 * in its succedent.<br/>
 * Let G be the goal the pruned subtree is attached to:
 * <ol>
 * <li>F is hidden in G.</li>
 * <li>The pruned subtree is rebuilt by applying the rules of the subtree on G: The proof
 * represented by the subtree is replayed.</li>
 * <li>F is uncovered in G.<br/>
 * Remark: F must not exist already in the sequent the process is applied on. Since a antecedent
 * respective succedent is a set of formulas the hiding mechanism of F does not work. An already
 * existing formula would be hidden.</li>
 * </ol>
 *
 * <p>
 * REMARK: Before you change this class, see the comment at the method <code>apply</code>.
 * </p>
 *
 * @author Benjamin Niedermann
 */
@NullMarked
public class DelayedCutProcessor implements Runnable {

    /**
     * The names of the taclets used by the process.
     */
    private static final String HIDE_RIGHT_TACLET = "hide_right";
    private static final String HIDE_LEFT_TACLET = "hide_left";
    private static final String CUT_TACLET = "cut";
    private static final int DEC_PRED_INDEX = 0;

    private final LinkedList<DelayedCutListener> listeners = new LinkedList<>();
    private final Proof proof;
    private final Node node;
    private final JTerm descisionPredicate;
    private final int mode;
    private boolean used = false;

    public void add(DelayedCutListener listener) {
        listeners.add(listener);
    }

    public void remove(DelayedCutListener listener) {
        listeners.remove(listener);
    }

    public static List<ApplicationCheck> getApplicationChecks() {
        List<ApplicationCheck> list = new LinkedList<>();
        list.add(new ApplicationCheck.NoNewSymbolsCheck());
        return list;
    }

    public DelayedCutProcessor(Proof proof, Node node, JTerm descisionPredicate, int mode) {
        super();
        this.proof = proof;
        this.node = node;
        this.descisionPredicate = descisionPredicate;
        this.mode = mode;
    }

    private @Nullable Goal find(Proof proof, Node node) {
        for (Goal goal : proof.openGoals()) {
            if (goal.node() == node) {
                return goal;
            }
        }
        return null;
    }

    public DelayedCut cut() {
        if (used) {
            throw new IllegalStateException(
                "For each cut a new object of this class must be created.");
        }
        used = true;
        for (DelayedCutListener listener : listeners) {
            listener.eventCutting();
        }
        // do not change the order of the following two statements!
        RuleApp firstAppliedRuleApp = node.getAppliedRuleApp();
        ImmutableList<Node> subtrees = Objects.requireNonNull(proof.pruneProof(node, false));

        DelayedCut delayedCut =
            new DelayedCut(proof, node, descisionPredicate, subtrees, mode, firstAppliedRuleApp);

        // apply the cut rule on the node.
        ImmutableList<Goal> result = cut(delayedCut);

        // hide the decision predicate.
        int indexForHiding = getGoalForHiding(result, delayedCut);
        Goal hide = indexForHiding == 0 ? result.head() : result.tail().head();
        delayedCut.setRemainingGoal(indexForHiding == 1 ? result.head() : result.tail().head());

        result = hide(delayedCut, hide);

        // rebuild the tree that has been pruned before.
        List<NodeGoalPair> openLeaves = rebuildSubTrees(delayedCut, result.head());

        // uncover the decision predicate.
        uncoverDecisionPredicate(delayedCut, openLeaves);

        for (DelayedCutListener listener : listeners) {
            listener.eventEnd(delayedCut);
        }

        return delayedCut;
    }

    /**
     * Applies the delayed-cut rule at the node of the given delayed cut object.
     *
     * @param cut The delayed cut data object.
     * @return The two goals resulting from the cut application.
     *         <p>
     *         The delayed-cut preprocessing stores the cut node as an open goal of the proof; the
     *         dereference of the (nullable) goal returned by the lookup is suppressed with a scoped
     *         key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private ImmutableList<Goal> cut(DelayedCut cut) {
        Goal goal = find(cut.getProof(), cut.getNode());

        TacletFilter filter = new TacletFilter() {
            @Override
            protected boolean filter(Taclet taclet) {
                return taclet.name().toString().equals(CUT_TACLET);
            }
        };

        ImmutableList<NoPosTacletApp> apps =
            goal.ruleAppIndex().getNoFindTaclet(filter, cut.getServices());
        assert apps.size() == 1;
        TacletApp app = apps.head();

        app = app.addCheckedInstantiation(app.uninstantiatedVars().iterator().next(),
            cut.getFormula(), cut.getServices(), true);
        ImmutableList<Goal> goals = goal.apply(Objects.requireNonNull(app));
        if (goals == null) {
            throw new IllegalStateException("Cut rule application was not applicable to the goal");
        }
        return goals;
    }

    private ImmutableList<Goal> apply(final String tacletName, Goal goal,
            PosInOccurrence pio) {
        TacletFilter filter = new TacletFilter() {
            @Override
            protected boolean filter(Taclet taclet) {
                return taclet.name().toString().equals(tacletName);
            }
        };

        ImmutableList<NoPosTacletApp> apps =
            goal.ruleAppIndex().getFindTaclet(filter, pio);
        assert apps.size() == 1;
        NoPosTacletApp app = apps.head();

        PosTacletApp app2 = Objects.requireNonNull(
            app.setPosInOccurrence(pio, goal.proof().getServices()));
        ImmutableList<Goal> goals = goal.apply(app2);
        if (goals == null) {
            throw new IllegalStateException(
                "Taclet " + tacletName + " was not applicable to the goal");
        }
        return goals;
    }

    /**
     * Hides the formula that has been added by the hide process.
     */
    private ImmutableList<Goal> hide(DelayedCut cut, Goal goal) {

        SequentFormula sf =
            getSequentFormula(goal, cut.isDecisionPredicateInAntecendet());

        PosInOccurrence pio =
            new PosInOccurrence(sf, PosInTerm.getTopLevel(), cut.isDecisionPredicateInAntecendet());

        ImmutableList<Goal> result = apply(getHideTacletName(cut), goal, pio);
        cut.setHideApp(result.head().node().getLocalIntroducedRules().iterator().next());
        return result;
    }

    /**
     * After applying the cut rule two goal result. The pruned subtree is added to one of these
     * goals. This method finds the the goal.
     * <p>
     * The branch label of a cut goal's node is always present; the dereference of the (nullable)
     * node annotation is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private int getGoalForHiding(ImmutableList<Goal> goals, DelayedCut cut) {
        assert goals.size() == 2;
        Goal[] goal = { goals.head(), goals.tail().head() };

        for (int i = 0; i < 2; i++) {
            String side = cut.isDecisionPredicateInAntecendet() ? "TRUE" : "FALSE";

            if (goal[i].node().getNodeInfo().getBranchLabel().endsWith(side)) {
                SequentFormula formula =
                    getSequentFormula(goal[i], cut.isDecisionPredicateInAntecendet());
                if (formula.formula() == cut.getFormula()) {
                    return i;
                }
            }
        }
        throw new IllegalStateException(
            "After a cut a goal belongs to the left or right side of the tree");
    }

    private String getHideTacletName(DelayedCut cut) {
        return cut.isDecisionPredicateInAntecendet() ? HIDE_LEFT_TACLET : HIDE_RIGHT_TACLET;
    }

    private SequentFormula getSequentFormula(Goal goal, boolean decPredInAnte) {
        return decPredInAnte ? goal.sequent().antecedent().get(DEC_PRED_INDEX)
                : goal.sequent().succedent().get(DEC_PRED_INDEX);

    }

    /**
     * Rebuilds the subtree pruned by the process, that is the rules are replayed.
     */
    private List<NodeGoalPair> rebuildSubTrees(DelayedCut cut, Goal goal) {
        LinkedList<NodeGoalPair> pairs = new LinkedList<>();
        LinkedList<NodeGoalPair> openLeaves = new LinkedList<>();

        add(pairs, openLeaves, cut.getSubtrees().iterator(),
            apply(cut.getNode(), goal, cut.getFirstAppliedRuleApp(), cut.getServices()));

        int totalNumber = 0;
        for (NodeGoalPair pair : pairs) {
            totalNumber += pair.node.countNodes();
        }

        int currentNumber = 0;
        while (!pairs.isEmpty()) {

            NodeGoalPair pair = Objects.requireNonNull(pairs.pollLast());

            RuleApp app = createNewRuleApp(pair, cut.getServices());

            totalNumber -= add(pairs, openLeaves, pair.node.childrenIterator(),
                apply(pair.node, pair.goal, app, cut.getServices()));

            for (DelayedCutListener listener : listeners) {
                listener.eventRebuildingTree(++currentNumber, totalNumber);
            }
        }
        return openLeaves;
    }

    /**
     * CAUTION: The order of the goals is crucial for the success of the delayed cut. Since the
     * method Goal::split() prepends goals to the current list. If you have some problems with the
     * delayed cut, have a look the Goal::split(), whether this has changed. Up to now the order
     * must therefore reversed, otherwise if the proof splits up into several branches the rules are
     * applied on the wrong nodes which results in exceptions.
     *
     * @param goal
     * @param app
     * @return
     *         <p>
     *         The instantiation of a schema variable of a checked taclet application is always
     *         present;
     *         the dereference of the (nullable) instantiation is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private LinkedList<Goal> apply(Goal goal, @Nullable RuleApp app, TermServices services) {
        if (app instanceof TacletApp tapp) {
            final SVInstantiations insts = tapp.instantiations();
            for (var entry : insts.getInstantiationMap()) {
                final SchemaVariable sv = entry.key();
                if (sv instanceof SkolemTermSV) {
                    final JTerm inst = (JTerm) insts.getInstantiation(sv);
                    services.getNamespaces().functions().remove(inst.op().name());
                }
            }
        }

        LinkedList<Goal> goals = new LinkedList<>();
        ImmutableList<Goal> childs = goal.apply(Objects.requireNonNull(app));

        // if the rule is a SMT rule, <code>childs</code> can be null.
        // if(childs == null){
        // return goals;
        // }
        for (Goal child : childs) {
            goals.addFirst(child);
        }
        return goals;
    }

    private LinkedList<Goal> apply(Node oldNode, Goal goal, @Nullable RuleApp app,
            TermServices services) {
        try {
            return apply(goal, app, services);
        } catch (Throwable e) {
            throw new RuntimeException("Problem with replaying node " + oldNode.serialNr(), e);
        }
    }

    /**
     * Based on an old rule application a new rule application is built. Mainly the position is
     * updated.
     */
    private @Nullable RuleApp createNewRuleApp(NodeGoalPair pair, Services services) {
        RuleApp oldRuleApp = Objects.requireNonNull(pair.node.getAppliedRuleApp());

        PosInOccurrence newPos = translate(pair, services);
        try {
            check(pair.goal, oldRuleApp, newPos, services);
        } catch (Throwable e) {
            throw new RuntimeException("Problem with replaying node " + pair.node.serialNr(), e);
        }

        if (oldRuleApp instanceof PosTacletApp app) {
            return PosTacletApp.createPosTacletApp((FindTaclet) app.taclet(), app.instantiations(),
                app.assumesFormulaInstantiations(), Objects.requireNonNull(newPos), services);
        }

        if (oldRuleApp instanceof IBuiltInRuleApp app) {
            return app.replacePos(Objects.requireNonNull(newPos));
        }

        return oldRuleApp;

    }

    private void check(Goal goal, final RuleApp app,
            @Nullable PosInOccurrence newPos, Services services) {
        if (newPos == null) {
            return;
        }
        if (app instanceof IBuiltInRuleApp) {
            BuiltInRule rule = (BuiltInRule) app.rule();
            if (rule.isApplicable(goal, newPos)) {
                return;
            }
            // for(RuleApp newApp: goal.ruleAppIndex().getBuiltInRules(goal,
            // newPos)){
            // if(app.rule().name().compareTo(newApp.rule().name()) == 0){
            // return;
            // }
            // }
            //
            throw new RuntimeException("Cannot apply built-in rule-app");

        }

        if (app instanceof TacletApp tacletApp) {
            NoPosTacletApp noPosApp = NoPosTacletApp.createNoPosTacletApp(tacletApp.taclet());
            if (noPosApp.matchFind(newPos, services) == null) {

                throw new RuntimeException("Cannot apply taclet-app");
            }
            return;
            // ImmutableList<ITacletApp> list =
            // goal.ruleAppIndex().getTacletAppAt(new TacletFilter() {
            //
            // @Override
            // protected boolean filter(Taclet taclet) {
            // return taclet.name().compareTo(app.rule().name()) == 0;
            // }
            // }, newPos, services);
            //
            // if(!list.isEmpty()){
            // return;
            // }
            //
            // throw new RuntimeException("Cannot apply taclet-app");
        }

        throw new RuntimeException("App is neither a BuiltInApp nor a TacletApp, it's  of type"
            + app.getClass().getName());

    }

    private @Nullable PosInOccurrence translate(NodeGoalPair pair, TermServices services) {
        RuleApp oldRuleApp = pair.node.getAppliedRuleApp();
        if (oldRuleApp == null || oldRuleApp.posInOccurrence() == null) {
            return null;
        }
        int formulaNumber =
            pair.node.sequent().formulaNumberInSequent(oldRuleApp.posInOccurrence().isInAntec(),
                oldRuleApp.posInOccurrence().sequentFormula());
        return PosInOccurrence.findInSequent(pair.goal.sequent(),
            formulaNumber,
            oldRuleApp.posInOccurrence().posInTerm());
    }

    /**
     * Used for rebuilding the tree: Joins the node of the old sub trees and the corresponding goals
     * in the new tree to one object. Return by reference: both <code>pairs</code> and
     * <code>openLeaves</code> are manipulated.
     * <p>
     * The number of iterator steps and the number of goals are kept in sync by the caller; the
     * dereference of the (nullable) polled goal is suppressed with a scoped key.
     */
    @SuppressWarnings("dereference.of.nullable")
    private int add(LinkedList<NodeGoalPair> pairs, LinkedList<NodeGoalPair> openLeaves,
            Iterator<Node> iterator, LinkedList<Goal> goals) {

        int leafNumber = 0;
        if (goals.isEmpty()) {
            return leafNumber;
        }
        while (iterator.hasNext()) {
            Goal matchedGoal = Objects.requireNonNull(goals.pollFirst());
            Node child = iterator.next();

            if (!child.leaf()) {
                pairs.add(new NodeGoalPair(child, matchedGoal));
            } else {
                if (!matchedGoal.node().isClosed()) {
                    openLeaves.add(new NodeGoalPair(child, matchedGoal));
                }
                leafNumber++;
            }
        }
        return leafNumber;

    }

    /**
     * This function uncovers the decision predicate that is hidden after applying the cut rule.
     * <p>
     * The application of the hide rule on an uncovered goal always yields a goal; the dereference
     * of the (nullable) application result is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private void uncoverDecisionPredicate(DelayedCut cut, List<NodeGoalPair> openLeaves) {
        ImmutableList<NodeGoalPair> list = ImmutableList.nil();
        for (NodeGoalPair pair : openLeaves) {
            list =
                list.append(new NodeGoalPair(pair.node,
                    pair.goal.apply(Objects.requireNonNull(cut.getHideApp())).head()));
        }
        cut.setGoalsAfterUncovering(list);
    }

    @Override
    public void run() {
        try {
            cut();
        } catch (Throwable throwable) {
            for (DelayedCutListener listener : listeners) {
                listener.eventException(throwable);
            }
        }
    }
}
