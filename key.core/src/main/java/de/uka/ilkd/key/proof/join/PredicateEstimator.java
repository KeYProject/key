/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.join;

import java.util.Comparator;
import java.util.Iterator;
import java.util.TreeSet;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Responsible for estimating decision predicates for a join.
 *
 * @author Benjamin Niedermann
 */
@NullMarked
public interface PredicateEstimator {
    PredicateEstimator STD_ESTIMATOR = new StdPredicateEstimator();

    /**
     * @param partner Structure comprising the partners of a join.
     * @param proof The underlying proof.
     * @return A decision predicate for the two nodes in partner. The predicate should be true in
     *         the sequent of the first node and false in the sequent of the second node.
     */
    Result estimate(ProspectivePartner partner, Proof proof);

    /**
     * Encapsulates a decision predicate for the delayed cut mechanism and the common parent node at
     * which to prune, i.e. apply the delayed cut.
     */
    interface Result {
        JTerm getPredicate();

        Node getCommonParent();
    }
}


/**
 * Tries to determine the decision predicate. The information about the predicate is extracted from
 * the labels of branches in the proof.
 *
 * @author Benjamin Niedermann
 */
@NullMarked
class StdPredicateEstimator implements PredicateEstimator {

    private static final String FALSE_LABEL = "FALSE";
    private static final String TRUE_LABEL = "TRUE";
    private static final String CUT_LABEL = "CUT:";

    /**
     * Estimates the predicate for the given partner pair based on the branch label of its first
     * different node.
     * <p>
     * The first different node is guaranteed to be present for a partner pair under evaluation; the
     * dereference of the (nullable) node is suppressed with a scoped key. The result carries the
     * nullable decision predicate (the user has to specify it) and the nullable parent of the first
     * different node (absent at the root); widening the interface would ripple into the GUI.
     */
    @Override
    @SuppressWarnings({ "NullAway", "dereference.of.nullable", "return.type.incompatible",
        "override.return.invalid" })
    public Result estimate(ProspectivePartner partner, final Proof proof) {
        final Node node = getFirstDifferentNode(partner);
        String branchLabel = node.getNodeInfo().getBranchLabel();
        if (branchLabel != null
                && (branchLabel.endsWith(TRUE_LABEL) || branchLabel.endsWith(FALSE_LABEL))) {
            final boolean positive = branchLabel.endsWith(TRUE_LABEL);
            String suffix = positive ? TRUE_LABEL : FALSE_LABEL;
            int index = branchLabel.lastIndexOf(suffix);
            branchLabel = branchLabel.substring(0, index);

            if (branchLabel.startsWith(CUT_LABEL)) {
                branchLabel = branchLabel.substring(CUT_LABEL.length());
            }

            final JTerm term = translate(branchLabel, proof.getServices());

            if (term != null) {
                return new Result() {

                    @Override
                    public JTerm getPredicate() {
                        if (!positive) {
                            return proof.getServices().getTermBuilder().not(term);
                        }
                        return term;
                    }

                    @Override
                    public Node getCommonParent() {
                        return node.parent();
                    }
                };

            }

        }

        return new Result() {

            @Override
            public @Nullable JTerm getPredicate() {
                // The decision predicate has to be specified by the user.
                return null;
            }

            @Override
            public Node getCommonParent() {
                return node.parent();
            }

        };
    }

    /**
     * Goes up to the common node of partner.getNode(0) and partner.getNode(1) and returns the next
     * node on the path to partner.getNode(0).
     *
     * @param partner The prospective partner object.
     * @return The next node on the path to partner.getNode(0).
     *         <p>
     *         Both nodes of a partner pair are always present; the dereferences of the (nullable)
     *         nodes
     *         assigned from the (nullable) partner accessor are suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private @Nullable Node getFirstDifferentNode(ProspectivePartner partner) {
        TreeSet<Node> set = new TreeSet<>(Comparator.comparingInt(Node::serialNr));

        Node node = partner.getNode(0);
        while (!node.root()) {
            set.add(node);
            node = node.parent();
        }
        if (node.root()) {
            set.add(node);
        }

        node = partner.getNode(1);
        while (node.parent() != null && !set.contains(node)) {
            node = node.parent();
        }

        if (set.contains(node)) {
            Iterator<Node> it = node.childrenIterator();
            while (it.hasNext()) {
                Node child = it.next();
                if (set.contains(child)) {
                    return child;
                }
            }
        }

        return null;
    }

    /**
     * Translates a branch label (without common prefixes such as "CUT:" etc.) to a term.
     *
     * @param estimation The branch label without prefix.
     * @param services The services object.
     * @return A term corresponding to the branch label.
     */
    private @Nullable JTerm translate(String estimation, Services services) {
        try {
            return new KeyIO(services).parseExpression(estimation);
        } catch (Throwable e) {
            return null;
        }
    }

}
