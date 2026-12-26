/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.prooftree;

import java.util.*;
import javax.swing.event.EventListenerList;
import javax.swing.event.TreeModelEvent;
import javax.swing.event.TreeModelListener;
import javax.swing.tree.TreeModel;
import javax.swing.tree.TreeNode;
import javax.swing.tree.TreePath;

import de.uka.ilkd.key.gui.prooftree.ProofTreeViewFilter.NodeFilter;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.settings.ProofIndependentSettings;

import org.key_project.prover.sequent.SequentChangeInfo;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * An implementation of TreeModel that can be displayed using the JTree class framework and reflects
 * the state of a {@link de.uka.ilkd.key.proof.Proof} object.
 *
 * <p>
 * The tree structure of the proof is transformed, so that nodes following each other on a long
 * branch are represented as kin, while new subtrees are displayed for branching points.
 *
 * <p>
 * There are thus two kinds of node in this TreeModel,
 * {@link de.uka.ilkd.key.gui.prooftree.GUIProofTreeNode}s, representing nodes of the displayed
 * proof, and {@link de.uka.ilkd.key.gui.prooftree.GUIBranchNode}s representing branching points.
 * (There is also one at the root.)
 */

@NullMarked
public class GUIProofTreeModel implements TreeModel, java.io.Serializable {
    private static final Logger LOGGER = LoggerFactory.getLogger(GUIProofTreeModel.class);

    private static final long serialVersionUID = 4253914848471158358L;
    private @Nullable Proof proof;
    private final ProofTreeListener proofTreeListener;
    private @Nullable NodeFilter activeNodeFilter = null;

    private final EventListenerList listenerList = new EventListenerList();

    private boolean attentive = true;

    private boolean batchGoalStateChange = false;

    /**
     * construct a GUIProofTreeModel that mirrors the given Proof.
     */
    public GUIProofTreeModel(Proof p) {
        if (p == null) {
            throw new IllegalArgumentException("null proof in " + "GUIProofTreeModel().");
        }
        this.proof = p;
        proofTreeListener = new ProofTreeListener();

        activeNodeFilter = ProofTreeViewFilter.activeNodeFilter();

        @SuppressWarnings("method.invocation.invalid")
        // the listener is only notified after the model is fully constructed
        GoalListener goalListener = new GoalListener() {

            @Override
            public void sequentChanged(Goal source, SequentChangeInfo sci) {}

            @Override
            public void goalReplaced(Goal source, Node parent, ImmutableList<Goal> newGoals) {}

            @Override
            public void automaticStateChanged(Goal source, boolean oldAutomatic,
                    boolean newAutomatic) {
                if (!batchGoalStateChange
                        && ProofTreeViewFilter.HIDE_INTERACTIVE_GOALS.isActive()) {
                    updateTree((GUIAbstractTreeNode) null);
                }
            }
        };

        p.openGoals().forEach(g -> g.addGoalListener(goalListener));
    }

    /**
     * Cleanup after a proof is disposed/abandoned to avoid memory leaks
     */
    public synchronized void clear() {
        if (proof != null) {
            proof.removeProofTreeListener(proofTreeListener);
        }
        proofTreeNodes.values().forEach(GUIAbstractTreeNode::flushCache);
        proofTreeNodes.clear();
        synchronized (branchNodes) {
            branchNodes.values().forEach(GUIAbstractTreeNode::flushCache);
            branchNodes.clear();
        }
        proof = null;
    }

    class ProofTreeListener extends ProofTreeAdapter {

        private @Nullable Node pruningInProcess;

        @Override
        public void proofStructureChanged(ProofTreeEvent e) {
            if (pruningInProcess != null) {
                return;
            }
            Node n = e.getNode();
            // we assume that there already is a "node" event for every other
            // type of event
            if (n != null) {
                updateTree(getProofTreeNode(n));
                return;
            }

            Goal g = e.getGoal();
            if (g != null) {
                updateTree(getProofTreeNode(g.node()));
            }

        }

        @Override
        public void proofIsBeingPruned(ProofTreeEvent e) {
            pruningInProcess = e.getNode();
        }

        /**
         * The proof tree under the node mentioned in the ProofTreeEvent is in pruning phase. The
         * subtree of node will be removed after this call but at this point the subtree can still
         * be traversed (e.g. in order to free the nodes in caches). The method proofPruned is
         * called, when the nodes are disconnect from node.
         */
        @Override
        public void proofPruned(ProofTreeEvent e) {
            Node nodeToPrune = pruningInProcess;
            if (nodeToPrune != null) {
                updateTree(getProofTreeNode(nodeToPrune));
            }
            pruningInProcess = null;
        }

        @Override
        public void proofGoalRemoved(ProofTreeEvent e) {
            if (pruningInProcess != null) {
                return;
            }
            if (globalFilterActive()) {
                updateTree((GUIAbstractTreeNode) null);
            } else {
                proofStructureChanged(e);
            }
        }

    }

    /**
     * This can be used to pause tree updates when many goals get their state changed at once. The
     * tree is updated automatically after this is set to false.
     */
    public synchronized void setBatchGoalStateChange(boolean value,
            @Nullable Collection<Node> nodesToUpdate) {
        if (!value && batchGoalStateChange) {
            if (nodesToUpdate == null || nodesToUpdate.isEmpty()) {
                updateTree((GUIAbstractTreeNode) null);
            } else {
                for (Node n : nodesToUpdate) {
                    updateTree(n);
                }
            }
        }
        batchGoalStateChange = value;
    }

    /**
     * Call this when the GUIProofTreeModel is no longer needed. GUIProofTreeModel registers a
     * Listener with its associated Proof object. This method unregisters that listener, which is a
     * good thing, as the proof maintains a reference to the listener, and the listener to the
     * GUIProofTreeModel, so it would never become GCed unless you call this method.
     *
     * <p>
     * Note that after calling <code>unregister</code>, this GUIProofTreeModel does not respond to
     * changes in the proof tree anymore.
     */
    public void unregister() {
        if (proof != null) {
            proof.removeProofTreeListener(proofTreeListener);
        }
    }

    public void register() {
        if (proof != null) {
            proof.addProofTreeListener(proofTreeListener);
        }
    }

    /**
     * Sets whether this object should respond to changes in the proof immediately.
     */
    public synchronized void setAttentive(boolean b) {
        LOGGER.debug("setAttentive: {}", b);
        if (b != attentive && proof != null && !proof.isDisposed()) {
            if (b) {
                proof.addProofTreeListener(proofTreeListener);
                // updateTree(null);
                if (globalFilterActive()) {
                    updateTree((GUIAbstractTreeNode) null);
                }
            } else {
                proof.removeProofTreeListener(proofTreeListener);
            }
            attentive = b;
        }
    }

    /**
     * returns true if the model responds to changes in the proof immediately
     */
    public boolean isAttentive() {
        return attentive;
    }

    /**
     * Adds a listener for the TreeModelEvent posted after the tree changes. Such events are
     * generated whenever the underlying Proof changes.
     *
     * @see #removeTreeModelListener
     * @param l the listener to add
     */
    @Override
    public void addTreeModelListener(TreeModelListener l) {
        listenerList.add(TreeModelListener.class, l);
    }

    /**
     * Removes a listener previously added with <B>addTreeModelListener()</B>.
     *
     * @see #addTreeModelListener
     * @param l the listener to remove
     */
    @Override
    public void removeTreeModelListener(TreeModelListener l) {
        listenerList.remove(TreeModelListener.class, l);
    }

    /**
     *
     * @return whether {@link ProofTreeViewFilter#HIDE_CLOSED_SUBTREES} is active.
     */
    public boolean hideClosedSubtrees() {
        return ProofTreeViewFilter.HIDE_CLOSED_SUBTREES.isActive();
    }

    /**
     *
     * @return whether {@link ProofTreeViewFilter#HIDE_INTERACTIVE_GOALS} is active.
     */
    public boolean hideInteractiveGoals() {
        return ProofTreeViewFilter.HIDE_INTERACTIVE_GOALS.isActive();
    }

    /**
     *
     * @return whether or nor one of {@link ProofTreeViewFilter#ALL_GLOBAL_FILTERS} is active.
     */
    public boolean globalFilterActive() {
        return Arrays.stream(ProofTreeViewFilter.ALL_GLOBAL_FILTERS)
                .anyMatch(ProofTreeViewFilter::isActive);
    }

    /**
     * @return whether the main branch of a split is continued in the branch of its parent
     */
    public boolean linearizedModeActive() {
        return ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .isProofTreeLinearized();
    }

    /**
     * Adopts the filters selected in the view settings and updates the tree. The view settings
     * may have changed while this model was not displayed.
     */
    public synchronized void restoreFilters() {
        activeNodeFilter = ProofTreeViewFilter.activeNodeFilter();
        updateTree((GUIAbstractTreeNode) null);
    }

    /**
     * Set filters active or inactive and update tree if necessary.
     * Always updates the filter and the tree.
     *
     * @param filter the filter
     * @param active whether to activate the filter
     */
    public synchronized void setFilter(@Nullable ProofTreeViewFilter filter, boolean active) {
        if (filter == null) {
            if (activeNodeFilter != null) {
                activeNodeFilter.setActive(false);
                activeNodeFilter = null;
            }
            updateTree((GUIAbstractTreeNode) null);
            return;
        }
        if (!filter.global()) {
            if (activeNodeFilter != null) {
                activeNodeFilter.setActive(false);
            }
            activeNodeFilter = active ? (NodeFilter) filter : null;
        }
        filter.setActive(active);
        updateTree((GUIAbstractTreeNode) null);
    }

    /**
     * Returns the child of {@code parent} at index {@code index} in the parent's child array.
     * {@code parent} must be a node previously obtained from this data source. This should not
     * return null if {@code index} is a valid index for {@code parent} (that is
     * {@code index >= 0 &&
     *  index  < getChildCount(parent)}).
     *
     * @param parent a node in the tree, obtained from this data source
     * @return the child of {@code parent} at index {@code index}
     *
     *         <p>
     *         The JDK declares a non-null return, although a filter miss or a stale child index
     *         yields {@code null} at run time. The swing tree only asks for children at indices
     *         below {@link #getChildCount(Object)}, so the {@code null} case is never reached on
     *         the happy path; the return type is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    @Override
    public synchronized Object getChild(Object parent, int index) {
        if (bypassNodeFilter()) {
            TreeNode guiParent = (TreeNode) parent;
            if (guiParent.getChildCount() > index) {
                return (Object) guiParent.getChildAt(index);
            }
        } else {
            NodeFilter filter = activeNodeFilter;
            if (filter != null) {
                Object child = filter.getChild(parent, index);
                if (child == null) {
                    return (Object) null;
                }
                return child;
            }
        }
        return (Object) null;
    }

    /**
     * @return whether the children should be read directly from the tree (whose branch nodes are
     *         already search-filtered) instead of through the active {@link NodeFilter}. While the
     *         collapsing search is active it takes precedence over an intermediate-step filter, so
     *         that the latter does not additionally hide (or surface) nodes among the matches.
     */
    private boolean bypassNodeFilter() {
        return activeNodeFilter == null || ProofTreeViewFilter.SEARCH.isActive();
    }

    /**
     * Returns the number of children of {@code parent}. Returns 0 if the node is a leaf or if it
     * has
     * no children. {@code parent} must be a node previously obtained from this data source.
     *
     * @param parent a node in the tree, obtained from this data source
     * @return the number of children of the node {@code parent}
     */
    @Override
    public synchronized int getChildCount(Object parent) {
        if (bypassNodeFilter()) {
            return ((TreeNode) parent).getChildCount();
        } else {
            NodeFilter filter = activeNodeFilter;
            if (filter == null) {
                // the by-pass test guarantees an active filter in this branch
                throw new NullPointerException("No active node filter available.");
            }
            return filter.getChildCount(parent);
        }
    }

    /**
     * Returns the index of child in parent.
     *
     * @param parent a node in the tree, obtained from this data source
     * @param child a child of parent, obtained from this data source
     * @return The index of child in parent
     *
     */
    @Override
    public synchronized int getIndexOfChild(Object parent, Object child) {
        TreeNode guiParent = (TreeNode) parent;
        if (bypassNodeFilter()) {
            for (int i = 0; i < guiParent.getChildCount(); i++) {
                if (guiParent.getChildAt(i) == child) {
                    return i;
                }
            }
        } else {
            NodeFilter filter = activeNodeFilter;
            if (filter == null) {
                // the by-pass test guarantees an active filter in this branch
                throw new NullPointerException("No active node filter available.");
            }
            return filter.getIndexOfChild(parent, child);
        }
        return -1;
    }

    /**
     * Returns the root of the tree. Returns null only if the tree has no nodes.
     *
     * @return the root of the tree
     *
     *         <p>
     *         The JDK declares a non-null return, although a model detached from its proof has no
     *         root and yields {@code null} at run time; the swing tree renders such a model
     *         without nodes. The {@code null} case is suppressed with a scoped key, while the
     *         loaded-proof case guards the root node before passing it on, because a loaded proof
     *         always has a root.
     */
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    @Override
    public synchronized Object getRoot() {
        if (proof == null) {
            return (Object) null;
        }
        Node root = proof.root();
        if (root == null) {
            // a loaded proof always has a root node
            throw new NullPointerException("No root node available.");
        }
        return getBranchNode(root, "Proof Tree");
    }

    /**
     * Returns true if <I>node</I> is a leaf. It is possible for this method to return false even if
     * <I>node</I> has no children. A directory in a filesystem, for example, may contain no files;
     * the node representing the directory is not a leaf, but it also has no children.
     *
     * @param guiNode a node in the tree, obtained from this data source
     * @return true if <I>node</I> is a leaf
     */
    @Override
    public synchronized boolean isLeaf(Object guiNode) {
        return ((TreeNode) guiNode).isLeaf();
    }

    /**
     * Messaged when the user has altered the value for the item identified by <I>path</I> to
     * <I>newValue</I>. We throw an exception, as proofs are not meant to be changed via the JTree
     * editing facility.
     *
     * @param path path to the node that the user has altered.
     * @param newValue the new value from the TreeCellEditor.
     */
    @Override
    public synchronized void valueForPathChanged(TreePath path, Object newValue) {
        if (path.getLastPathComponent() instanceof GUIBranchNode) {
            ((GUIBranchNode) path.getLastPathComponent()).setLabel((String) newValue);
        }
    }

    /**
     * Take the appropriate actions after a change in the Proof. Currently, this means throwing all
     * cached Information away and fire an indiscriminating TreeStructureChanged event. This should
     * probably be made more efficient.
     *
     * @param trn tree node to update.
     */
    private synchronized void updateTree(@Nullable GUIAbstractTreeNode trn) {
        if (proof == null) {
            return;
        }

        // The proof may have changed; drop the search filter's memoized match information so the
        // collapsing search reflects the new proof state. A changed match anywhere can also change
        // which ancestor branches are shown (a branch that had no match may now contain one), so a
        // partial update does not suffice: force a full rebuild.
        if (ProofTreeViewFilter.SEARCH.isActive()) {
            ProofTreeViewFilter.SEARCH.invalidateCache();
            trn = null;
        }

        // If possible, redraw only a certain subtree
        // starting from the lowermost parent of trn that is not hidden
        while (trn != null && trn != getRoot()) {
            Node trnNode = trn.getNode();
            if (trnNode == null || !ProofTreeViewFilter.hiddenByGlobalFilters(trnNode)) {
                break;
            }
            trn = (GUIAbstractTreeNode) trn.getParent();
        }

        // bigger change, redraw whole tree
        if (trn == null || trn == getRoot()) {
            proofTreeNodes.clear();
            branchNodes.clear();
            fireTreeStructureChanged(new Object[] { getRoot() });
            return;
        }

        flushCaches(trn);
        // also flush the current node, it might be an OSS conceiving children in this step
        trn.flushCache();
        GUIAbstractTreeNode parentNode = (GUIAbstractTreeNode) trn.getParent();
        if (parentNode == null) {
            // a non-root node of the display tree always has a parent
            throw new NullPointerException("No parent of the tree node.");
        }
        TreeNode[] path = parentNode.getPath();
        fireTreeStructureChanged(path);
    }

    public synchronized void updateTree(@Nullable Node p_node) {
        if (p_node == null) {
            updateTree((GUIAbstractTreeNode) null);
        } else {
            updateTree(getProofTreeNode(p_node));
        }
    }

    private void flushCaches(TreeNode trn) {
        final GUIAbstractTreeNode node = (GUIAbstractTreeNode) trn;
        Node proofNode = node.getNode();
        if (proofNode == null) {
            // a displayed node always refers back to its proof node
            throw new NullPointerException("No proof node available.");
        }
        flushCaches(node.findBranchStart(proofNode));
    }

    private void flushCaches(Node n) {
        final ArrayDeque<Node> workingList = new ArrayDeque<>();
        workingList.push(n);
        while (!workingList.isEmpty()) {
            Node node = workingList.pop();
            GUIAbstractTreeNode treeNode = findBranch(node);
            if (treeNode == null) {
                // in linearized mode, the main branch does not have a BranchNode
                treeNode = linearizedModeActive() ? find(node) : null;
                if (treeNode == null) {
                    continue;
                }
            }
            treeNode.flushCache();
            while (true) {
                List<Node> nextList = treeNode.findChild(node);
                Node nextN = nextList.size() == 1 ? nextList.get(0) : null;
                if (nextN == null) {
                    break;
                }
                node = nextN;
            }

            for (int i = 0; i != node.childrenCount(); ++i) {
                if (!ProofTreeViewFilter.hiddenByGlobalFilters(node.child(i))) {
                    workingList.push(node.child(i));
                }
            }
        }
    }

    /**
     * Notify all listeners that have registered interest for notification on treeStructureChanged
     * events.
     */
    protected void fireTreeStructureChanged(Object[] path) {
        final TreeModelEvent event = new TreeModelEvent(this, path);
        // Guaranteed to return a non-null array
        final TreeModelListener[] listeners = listenerList.getListeners(TreeModelListener.class);
        // getListeners returns the listeners last to first: this loop notifies
        // them in the order of their registration
        for (int i = listeners.length - 1; i >= 0; i -= 1) {
            listeners[i].treeStructureChanged(event);
        }
    }

    // caches for the GUIProofTreeNode and GUIBranchNode objects
    // generated to represent the nodes and subtrees of the proof.

    private final WeakHashMap<Node, GUIAbstractTreeNode> proofTreeNodes = new WeakHashMap<>();
    private final WeakHashMap<Node, GUIBranchNode> branchNodes = new WeakHashMap<>();

    /**
     * Return the GUIProofTreeNode corresponding to node n, if one has already been generated, and
     * null otherwise.
     */
    public @Nullable GUIAbstractTreeNode find(Node n) {
        return proofTreeNodes.get(n);
    }

    /**
     * Return the GUIProofTreeNode corresponding to node n. Generate one if necessary.
     */
    public synchronized GUIAbstractTreeNode getProofTreeNode(Node n) {
        GUIAbstractTreeNode res = find(n);
        if (res == null) {
            res = new GUIProofTreeNode(this, n);
            proofTreeNodes.put(n, res);
        }
        return res;
    }

    /**
     * Return the GUIBranchNode corresponding to the subtree rooted at n, if one has already been
     * generated, and null otherwise.
     */
    public @Nullable GUIBranchNode findBranch(Node n) {
        return branchNodes.get(n);
    }

    /**
     * Return the GUIBranchNode corresponding to the subtree rooted at n. Generate one if necessary,
     * using label as the subtree label.
     */
    public GUIBranchNode getBranchNode(Node n, Object label) {
        synchronized (branchNodes) {
            GUIBranchNode res = findBranch(n);
            if (res == null) {
                res = new GUIBranchNode(this, n, label);
                branchNodes.put(n, res);
            }
            return res;
        }
    }

    public @Nullable NodeFilter getActiveNodeFilter() {
        return activeNodeFilter;
    }

}
