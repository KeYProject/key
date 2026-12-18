/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.prooftree;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import java.util.Objects;
import javax.swing.JTree;
import javax.swing.tree.TreeModel;
import javax.swing.tree.TreeNode;
import javax.swing.tree.TreePath;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ViewSettings;

import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the tree paths, the filters and the expansion of the proof tree model.
 */
public class GUIProofTreeModelTest {
    private static final Path EXAMPLE_DIR =
        Objects.requireNonNull(FindResources.getExampleDirectory());
    /** A propositional problem whose proof has nested branches. */
    private static final String EXAMPLE = "standard_key/prop_log/allClausesLength4.key";
    /** The automatic proof search stops with open and closed branches after these steps. */
    private static final int MAX_STEPS = 150;

    private static final ViewSettings VIEW_SETTINGS =
        ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();

    private static KeYEnvironment<DefaultUserInterfaceControl> env;
    private static Proof proof;

    @BeforeAll
    static void loadProof() throws Exception {
        env = KeYEnvironment.load(EXAMPLE_DIR.resolve(EXAMPLE));
        proof = env.getLoadedProof();
        proof.getSettings().getStrategySettings().setMaxSteps(MAX_STEPS);
        env.getProofControl().startAndWaitForAutoMode(proof);
        assertFalse(proof.closed());
        boolean closedBranch = false;
        for (Iterator<Node> it = proof.root().subtreeIterator(); it.hasNext();) {
            closedBranch |= it.next().isClosed();
        }
        assertTrue(closedBranch);
    }

    @AfterAll
    static void disposeProof() {
        env.dispose();
    }

    @AfterEach
    void resetViewSettings() {
        VIEW_SETTINGS.setProofTreeLinearized(false);
        VIEW_SETTINGS.setHideIntermediateProofsteps(false);
        VIEW_SETTINGS.setHideAutomodeProofsteps(false);
        VIEW_SETTINGS.setHideClosedSubtrees(false);
    }

    @Test
    void pathOfNodeDoesNotDependOnRequestedChildren() {
        assertPathsDoNotDependOnRequestedChildren(4);
    }

    @Test
    void pathOfNodeDoesNotDependOnRequestedChildrenInLinearizedMode() {
        VIEW_SETTINGS.setProofTreeLinearized(true);
        assertPathsDoNotDependOnRequestedChildren(3);
    }

    @Test
    void pathOfNodeDoesNotDependOnRequestedChildrenWithHiddenClosedSubtrees() {
        // the closed siblings of a branch are hidden, the branch continues the one of its parent
        VIEW_SETTINGS.setHideClosedSubtrees(true);
        assertPathsDoNotDependOnRequestedChildren(2);
    }

    /**
     * The path of a node is computed from the proof as long as the tree has not requested the
     * children of its branch. It has to be the path the tree uses afterwards.
     *
     * @param minDepth the length the longest path has at least
     */
    private void assertPathsDoNotDependOnRequestedChildren(int minDepth) {
        int maxLength = 0;
        for (Iterator<Node> it = proof.root().subtreeIterator(); it.hasNext();) {
            final Node node = it.next();
            if (isHidden(node)) {
                continue;
            }
            final GUIProofTreeModel model = new GUIProofTreeModel(proof);
            final TreeNode[] computed = model.getProofTreeNode(node).getPath();
            requestAllChildren((TreeNode) model.getRoot());
            final TreeNode[] requested = model.getProofTreeNode(node).getPath();
            assertArrayEquals(requested, computed, "path of node " + node.serialNr());
            assertSame(model.getRoot(), computed[0], "path of node " + node.serialNr());
            maxLength = Math.max(maxLength, computed.length);
        }
        assertTrue(maxLength >= minDepth, "longest path: " + maxLength);
    }

    @Test
    void restoringTheFiltersKeepsTheNodeFilterOfTheViewSettings() {
        VIEW_SETTINGS.setHideIntermediateProofsteps(true);
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        model.restoreFilters();
        assertTrue(VIEW_SETTINGS.getHideIntermediateProofsteps());
        assertSame(ProofTreeViewFilter.HIDE_INTERMEDIATE, model.getActiveNodeFilter());

        // the view settings may change while another proof is displayed
        VIEW_SETTINGS.setHideIntermediateProofsteps(false);
        VIEW_SETTINGS.setHideAutomodeProofsteps(true);
        model.restoreFilters();
        assertTrue(VIEW_SETTINGS.getHideAutomodeProofsteps());
        assertSame(ProofTreeViewFilter.ONLY_INTERACTIVE, model.getActiveNodeFilter());
    }

    @Test
    void expandAllBelowABranchShowsItsSubtree() {
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final JTree tree = new JTree(model);
        final TreePath root = new TreePath(model.getRoot());
        ProofTreeExpansionState.collapseAll(tree);
        tree.expandPath(root);

        ProofTreeExpansionState.expandAllBelow(tree, root, path -> true);

        assertEquals(countNodes(model, model.getRoot()), tree.getRowCount());
    }

    @Test
    void expandAllBelowAProofNodeExpandsTheBranchesThatFollowIt() {
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final JTree tree = new JTree(model);
        final TreePath root = new TreePath(model.getRoot());
        ProofTreeExpansionState.collapseAll(tree);
        tree.expandPath(root);

        final ProofTreePopupFactory.ProofTreeContext context =
            new ProofTreePopupFactory.ProofTreeContext();
        context.delegateView = tree;
        context.branch = root;
        context.path = root.pathByAddingChild(model.getChild(model.getRoot(), 0));
        final List<TreePath> below = ProofTreePopupFactory.pathsBelow(context);
        assertEquals(nonLeafChildren(model, model.getRoot()), below);

        for (TreePath path : below) {
            ProofTreeExpansionState.expandAllBelow(tree, path, p -> true);
        }
        assertEquals(countNodes(model, model.getRoot()), tree.getRowCount());
    }

    /**
     * @return whether the node or one of its ancestors is hidden by a global filter
     */
    private static boolean isHidden(Node node) {
        for (Node n = node; n.parent() != null; n = n.parent()) {
            if (ProofTreeViewFilter.hiddenByGlobalFilters(n)) {
                return true;
            }
        }
        return false;
    }

    @Test
    void ossNodesOfDisplayedBranchesAreExpanded() {
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final JTree tree = new JTree(model);
        final TreePath root = new TreePath(model.getRoot());
        // expands the branches, the nodes of the One Step Simplifier stay collapsed
        ProofTreeExpansionState.expandAllBelow(tree, root, ProofTreePopupFactory::ossPathFilter);
        final List<TreePath> ossNodes = new ArrayList<>();
        collectOSSNodes(model, root, ossNodes);
        assertFalse(ossNodes.isEmpty());
        assertTrue(ossNodes.stream().noneMatch(tree::isExpanded));
        final TreePath collapsedBranch = ossNodes.get(ossNodes.size() - 1).getParentPath();
        tree.collapsePath(collapsedBranch);

        ProofTreeExpansionState.expandOSSNodesBelow(tree, root);
        assertFalse(tree.isExpanded(collapsedBranch));
        for (TreePath ossNode : ossNodes) {
            assertEquals(!collapsedBranch.isDescendant(ossNode), tree.isExpanded(ossNode));
        }
    }

    /**
     * The tree keeps the expansion state of the nodes below a collapsed branch. Collapsing the
     * One Step Simplifier nodes has to reach them as well.
     */
    @Test
    void collapsingOSSNodesReachesCollapsedBranches() {
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final JTree tree = new JTree(model);
        final ProofTreeExpansionState expansionState = new ProofTreeExpansionState(tree);
        final TreePath root = new TreePath(model.getRoot());
        ProofTreeExpansionState.expandAllBelow(tree, root, path -> true);
        final List<TreePath> ossNodes = new ArrayList<>();
        collectOSSNodes(model, root, ossNodes);
        assertFalse(ossNodes.isEmpty());
        assertTrue(ossNodes.stream().allMatch(tree::isExpanded));
        final TreePath collapsedBranch = ossNodes.get(ossNodes.size() - 1).getParentPath();
        final TreePath collapsedAncestor = collapsedBranch.getParentPath();
        tree.collapsePath(collapsedBranch);
        tree.collapsePath(collapsedAncestor);

        expansionState.collapseOSSNodes();

        assertFalse(tree.isExpanded(collapsedAncestor));
        assertTrue(ossNodes.stream().noneMatch(tree::isExpanded));
        tree.expandPath(collapsedAncestor);
        assertFalse(tree.isExpanded(collapsedBranch));
        tree.expandPath(collapsedBranch);
        assertTrue(ossNodes.stream().noneMatch(tree::isExpanded));
    }

    private static void collectOSSNodes(TreeModel model, TreePath path, List<TreePath> result) {
        final Object node = path.getLastPathComponent();
        for (int i = 0, count = model.getChildCount(node); i < count; i++) {
            final Object child = model.getChild(node, i);
            if (model.isLeaf(child)) {
                continue;
            }
            final TreePath childPath = path.pathByAddingChild(child);
            if (child instanceof GUIProofTreeNode) {
                result.add(childPath);
            } else {
                collectOSSNodes(model, childPath, result);
            }
        }
    }

    private static void requestAllChildren(TreeNode node) {
        for (int i = 0, count = node.getChildCount(); i < count; i++) {
            requestAllChildren(node.getChildAt(i));
        }
    }

    private static List<TreePath> nonLeafChildren(TreeModel model, Object parent) {
        final List<TreePath> result = new ArrayList<>();
        for (int i = 0, count = model.getChildCount(parent); i < count; i++) {
            final Object child = model.getChild(parent, i);
            if (!model.isLeaf(child)) {
                result.add(new TreePath(parent).pathByAddingChild(child));
            }
        }
        return result;
    }

    private static int countNodes(TreeModel model, Object node) {
        int result = 1;
        for (int i = 0, count = model.getChildCount(node); i < count; i++) {
            result += countNodes(model, model.getChild(node, i));
        }
        return result;
    }
}
