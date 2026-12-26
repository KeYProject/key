/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.prooftree;

import java.lang.reflect.InvocationTargetException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import java.util.Objects;
import javax.swing.JTree;
import javax.swing.SwingUtilities;
import javax.swing.tree.TreeModel;
import javax.swing.tree.TreeNode;
import javax.swing.tree.TreePath;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.PathConfig;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ViewSettings;

import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Assumptions;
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
@SuppressWarnings("initialization.static.field.uninitialized")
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
        // the tests change settings, which must not reach the settings files of the user
        Assumptions.assumeTrue(PathConfig.DISREGARD_SETTINGS,
            "run with -D" + PathConfig.DISREGARD_SETTINGS_PROPERTY + "=true");
        env = KeYEnvironment.load(EXAMPLE_DIR.resolve(EXAMPLE));
        proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
        proof.getSettings().getStrategySettings().setMaxSteps(MAX_STEPS);
        Objects.requireNonNull(env.getProofControl(), "proof control")
                .startAndWaitForAutoMode(proof);
        assertFalse(proof.closed());
        boolean closedBranch = false;
        for (Iterator<Node> it = Objects.requireNonNull(proof.root(), "proof root")
                .subtreeIterator(); it.hasNext();) {
            closedBranch |= it.next().isClosed();
        }
        assertTrue(closedBranch);
    }

    @AfterAll
    static void disposeProof() {
        if (env != null) {
            env.dispose();
        }
    }

    @AfterEach
    void resetViewSettings() {
        VIEW_SETTINGS.setProofTreeLinearized(false);
        VIEW_SETTINGS.setHideIntermediateProofsteps(false);
        VIEW_SETTINGS.setHideAutomodeProofsteps(false);
        VIEW_SETTINGS.setHideClosedSubtrees(false);
        VIEW_SETTINGS.setProofTreeExpandOSSNodes(false);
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
        for (Iterator<Node> it = Objects.requireNonNull(proof.root(), "proof root")
                .subtreeIterator(); it.hasNext();) {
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
        Node n = node;
        Node parent = n.parent();
        while (parent != null) {
            if (ProofTreeViewFilter.hiddenByGlobalFilters(n)) {
                return true;
            }
            n = parent;
            parent = n.parent();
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

    /**
     * The tree collapses the part below a changed path of its model. With the option switched
     * on, the One Step Simplifier nodes displayed there are expanded again.
     */
    @Test
    void ossNodesAreExpandedAgainAfterAChangeOfTheModel() throws Exception {
        VIEW_SETTINGS.setProofTreeExpandOSSNodes(true);
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final List<TreePath> ossNodesOfBranch = new ArrayList<>();
        final JTree[] tree = new JTree[1];
        onEdt(() -> {
            tree[0] = new JTree(model);
            new ProofTreeExpansionState(tree[0]);
            final TreePath root = new TreePath(model.getRoot());
            ProofTreeExpansionState.expandAllBelow(tree[0], root, path -> true);
            final List<TreePath> ossNodes = new ArrayList<>();
            collectOSSNodes(model, root, ossNodes);
            final TreePath changed = ossNodes.get(ossNodes.size() - 1);
            assertTrue(changed.getPathCount() > 2, "the node is below a branch of the root");
            ossNodes.stream().filter(n -> n.getParentPath().equals(changed.getParentPath()))
                    .forEach(ossNodesOfBranch::add);
            assertTrue(ossNodesOfBranch.stream().allMatch(tree[0]::isExpanded));

            model.updateTree(((GUIProofTreeNode) changed.getLastPathComponent()).getNode());

            assertTrue(tree[0].isExpanded(changed.getParentPath()));
            assertTrue(ossNodesOfBranch.stream().noneMatch(tree[0]::isExpanded));
        });
        // the nodes are expanded once the tree has handled the change
        onEdt(() -> assertTrue(ossNodesOfBranch.stream().allMatch(tree[0]::isExpanded)));
    }

    /**
     * The expansion after a change of the model is deferred. It is skipped if the option has
     * been switched off meanwhile.
     */
    @Test
    void ossNodesStayCollapsedIfTheOptionIsSwitchedOffAfterAChange() throws Exception {
        VIEW_SETTINGS.setProofTreeExpandOSSNodes(true);
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final List<TreePath> ossNodes = new ArrayList<>();
        final JTree[] tree = new JTree[1];
        onEdt(() -> {
            tree[0] = new JTree(model);
            final ProofTreeExpansionState expansionState = new ProofTreeExpansionState(tree[0]);
            final TreePath root = new TreePath(model.getRoot());
            ProofTreeExpansionState.expandAllBelow(tree[0], root, path -> true);
            collectOSSNodes(model, root, ossNodes);
            final TreePath changed = ossNodes.get(ossNodes.size() - 1);

            model.updateTree(((GUIProofTreeNode) changed.getLastPathComponent()).getNode());
            VIEW_SETTINGS.setProofTreeExpandOSSNodes(false);
            expansionState.collapseOSSNodes();
        });
        onEdt(() -> assertTrue(ossNodes.stream().noneMatch(tree[0]::isExpanded)));
    }

    /**
     * A change of the model below a branch must not make the expansion state forget that the
     * ancestors of the branch are expanded.
     */
    @Test
    void collapsingOSSNodesAfterAChangeOfTheModelKeepsTheBranchesExpanded() {
        final GUIProofTreeModel model = new GUIProofTreeModel(proof);
        final JTree tree = new JTree(model);
        final ProofTreeExpansionState expansionState = new ProofTreeExpansionState(tree);
        final TreePath root = new TreePath(model.getRoot());
        ProofTreeExpansionState.expandAllBelow(tree, root, path -> true);
        final List<TreePath> ossNodes = new ArrayList<>();
        collectOSSNodes(model, root, ossNodes);
        final TreePath changed = ossNodes.get(ossNodes.size() - 1);
        model.updateTree(((GUIProofTreeNode) changed.getLastPathComponent()).getNode());
        final List<TreePath> expandedBranches = new ArrayList<>();
        for (int i = 0; i < tree.getRowCount(); i++) {
            final TreePath path = tree.getPathForRow(i);
            if (tree.isExpanded(path) && !ProofTreeExpansionState.isOSSNode(path)) {
                expandedBranches.add(path);
            }
        }
        assertTrue(expandedBranches.size() > 2);

        expansionState.collapseOSSNodes();

        assertTrue(expandedBranches.stream().allMatch(tree::isExpanded));
        assertTrue(ossNodes.stream().noneMatch(tree::isExpanded));
    }

    /**
     * Runs the action on the event dispatch thread, after the events queued there.
     */
    private static void onEdt(Runnable action) throws Exception {
        try {
            SwingUtilities.invokeAndWait(action);
        } catch (InvocationTargetException e) {
            if (e.getCause() instanceof Error error) {
                throw error;
            }
            throw e;
        }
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
