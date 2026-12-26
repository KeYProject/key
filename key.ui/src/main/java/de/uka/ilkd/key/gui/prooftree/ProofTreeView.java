/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.prooftree;

import java.awt.*;
import java.awt.event.*;
import java.util.*;
import java.util.List;
import javax.swing.*;
import javax.swing.event.TreeSelectionEvent;
import javax.swing.event.TreeSelectionListener;
import javax.swing.plaf.TreeUI;
import javax.swing.plaf.basic.BasicTreeUI;
import javax.swing.plaf.metal.MetalTreeUI;
import javax.swing.tree.*;

import de.uka.ilkd.key.control.AutoModeListener;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.core.KeYSelectionEvent;
import de.uka.ilkd.key.core.KeYSelectionListener;
import de.uka.ilkd.key.gui.GUIListener;
import de.uka.ilkd.key.gui.NodeInfoVisualizer;
import de.uka.ilkd.key.gui.NodeInfoVisualizerListener;
import de.uka.ilkd.key.gui.colors.ColorSettings;
import de.uka.ilkd.key.gui.configuration.Config;
import de.uka.ilkd.key.gui.configuration.ConfigChangeListener;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension;
import de.uka.ilkd.key.gui.extension.api.TabPanel;
import de.uka.ilkd.key.gui.extension.impl.KeYGuiExtensionFacade;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.gui.keyshortcuts.KeyStrokeManager;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.pp.PrettyPrinter;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.reference.ClosedBy;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.util.ThreadUtilities;

import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import bibliothek.gui.dock.common.action.CAction;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * The proof tree view, showing the nodes of the proof.
 * Usually shown as a tab in the lower left panel.
 */
@NullMarked
// The view builds its Swing children in the constructor and receives the mediator via
// setMediator() afterwards; the Initialization Checker cannot model that pattern.
@SuppressWarnings({ "initialization.fields.uninitialized",
    "initialization.method.invocation.invalid" })
public class ProofTreeView extends JPanel implements TabPanel {
    public static final ColorSettings.ColorProperty GRAY_COLOR =
        ColorSettings.define("[proofTree]gray", "", Color.DARK_GRAY, Color.LIGHT_GRAY);

    public static final ColorSettings.ColorProperty LIGHT_BLUE_COLOR =
        ColorSettings.define("[proofTree]lightBlue", "", new Color(230, 254, 255));
    /**
     * Color used for closed goals.
     */
    public static final ColorSettings.ColorProperty DARK_GREEN_COLOR =
        ColorSettings.define("[proofTree]darkGreen", "used for closed goals",
            new Color(0, 128, 51),
            new Color(100, 255, 102));

    /**
     * Color used for open goals.
     */
    public static final ColorSettings.ColorProperty DARK_RED_COLOR =
        ColorSettings.define("[proofTree]darkRed", "used for open goals",
            new Color(191, 0, 0),
            new Color(191, 120, 120));
    /**
     * Color used for linked goals.
     */
    public static final ColorSettings.ColorProperty PINK_COLOR =
        ColorSettings.define("[proofTree]pink", "",
            new Color(255, 0, 240));
    public static final ColorSettings.ColorProperty ORANGE_COLOR =
        ColorSettings.define("[proofTree]orange", "",
            new Color(255, 140, 0),
            new Color(255, 180, 40));

    /**
     * KeYStroke for the search panel: STRG+SHIFT+F
     */
    public static final KeyStroke SEARCH_KEY_STROKE = KeyStroke.getKeyStroke(KeyEvent.VK_F,
        KeyStrokeManager.MULTI_KEY_MASK);

    private static final Logger LOGGER = LoggerFactory.getLogger(ProofTreeView.class);

    /**
     * Number of modified subtrees changed by one automatic run {@link GUIProofTreeProofListener}
     * which if exceeded cause the whole tree to be updated (not just the affected subtrees).
     */
    private static final int MAX_PARTIAL_TREE_UPDATES = 16;

    /**
     * The JTree that is used for actual display and interaction
     */
    final JTree delegateView;

    /**
     * the model that is displayed by the delegateView
     */
    private @Nullable GUIProofTreeModel delegateModel;

    /**
     * the mediator is stored here
     */
    private KeYMediator mediator;

    /**
     * Stores for each loaded proof the view state
     */
    private final WeakHashMap<Proof, ProofTreeViewState> viewStates = new WeakHashMap<>(20);

    /**
     * The (currently selected) proof this view shows.
     */
    private @Nullable Proof proof;

    /**
     * the expansion state of the proof tree
     */
    private @Nullable ProofTreeExpansionState expansionState;

    /**
     * listener
     */
    private final GUIProofTreeProofListener proofListener;
    private final GUITreeSelectionListener treeSelectionListener;
    private final GUIProofTreeGUIListener guiListener;

    /**
     * Updates relevant nodes in the proof tree whenever a {@link NodeInfoVisualizer} is opened or
     * closed.
     */
    private final NodeInfoVisualizerListener nodeInfoVisListener =
        new NodeInfoVisualizerListener() {

            @Override
            public void visualizerUnregistered(NodeInfoVisualizer vis) {
                Node node = Objects.requireNonNull(vis.getNode(), "No proof node available.");
                if (node.proof() != null && !node.proof().isDisposed() && node.proof() == proof) {
                    // {@code delegateModel} is a field whose refinement is lost across the
                    // method calls below; work on a local copy.
                    GUIProofTreeModel model =
                        Objects.requireNonNull(delegateModel, "No delegate model available.");
                    model.updateTree(node);
                }
            }

            @Override
            public void visualizerRegistered(NodeInfoVisualizer vis) {
                // {@code delegateModel} is a field whose refinement is lost across the
                // method calls below; work on a local copy.
                GUIProofTreeModel model =
                    Objects.requireNonNull(delegateModel, "No delegate model available.");
                model.updateTree(vis.getNode());
            }
        };

    /**
     * The lambda body calls {@link #setProofTreeFont()} on {@code this} while the receiver is
     * still under initialization (EISOP initialization check); safe here since the change listener
     * only fires after construction completes, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    private final ConfigChangeListener configChangeListener = e -> setProofTreeFont();

    /**
     * Roots of subtrees containing all nodes to which rules have been applied; this is used when
     * auto mode is active
     */
    private @Nullable ImmutableList<Node> modifiedSubtrees = null;

    /**
     * the search dialog
     */
    private final ProofTreeSearchBar proofTreeSearchPanel;

    private int iconHeight = 12;

    /**
     * Creates a new proof tree container.
     *
     * @param m the mediator
     *
     *        The {@code this}-configuration calls, the listener registrations and the
     *        extension-keyboard
     *        installation below happen while the receiver is still under initialization (EISOP
     *        initialization check); safe here since all registered listeners and extensions only
     *        react
     *        to events after construction completes. The cell-renderer and search-panel arguments
     *        are
     *        similarly bound to {@code this} before it is fully initialized and the renderer
     *        argument
     *        stays {@code null} only when {@code JTree}'s built-in renderer (always a
     *        {@link DefaultTreeCellRenderer}) was already replaced, which the constructor never
     *        does,
     *        suppressed with scoped keys. The {@code mediator} field is assigned inside
     *        {@link #setMediator(KeYMediator)} which the checker cannot track back into this
     *        constructor, so the uninitialized-field check is suppressed as well.
     */
    // InputEvent.CTRL_MASK is deprecated in favour of CTRL_DOWN_MASK, but switching the modifier
    // set changes KeyStroke matching for these pre-existing bindings.
    @SuppressWarnings({ "deprecation", "argument.type.incompatible",
        "assignment.type.incompatible" })
    // the constructor hands "this" (under initialization) to helpers that only store it
    public ProofTreeView(KeYMediator m) {
        proofListener = new GUIProofTreeProofListener();
        guiListener = new GUIProofTreeGUIListener();
        delegateView = new JTree(new DefaultMutableTreeNode("No proof loaded")) {
            @Override
            @SuppressWarnings({ "override.return.invalid", "dereference.of.nullable" })
            // Swing permits a null tooltip; the outer view field is assigned right after the
            // anonymous tree is created and is only read when the tooltip is requested
            public @Nullable String getToolTipText(MouseEvent mouseEvent) {
                /*
                 * For performance reasons, we want to make sure that the tooltips are only rendered
                 * when they are really needed. Therefore, they are now lazily generated and can
                 * also be disabled completely.
                 */
                if (!ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                        .isShowProofTreeTooltips()) {
                    return null;
                }
                TreePath path = getPathForLocation(mouseEvent.getX(), mouseEvent.getY());
                if (path == null) {
                    return null;
                }
                var last = path.getLastPathComponent();

                if (last instanceof GUIAbstractTreeNode node) {

                    Style style = renderer.initStyleForNode(node);
                    final Style.@Nullable Tooltip tooltip = style.tooltip;
                    if (tooltip != null) {
                        Node proofNode = Objects.requireNonNull(node.getNode(),
                            "No proof node available.");
                        return renderTooltip(tooltip, proofNode.proof().getServices());
                    }
                }

                return super.getToolTipText(mouseEvent);
            }

            @Override
            public void setFont(@Nullable Font font) {
                if (font != null) {
                    iconHeight = font.getSize();
                }
                super.setFont(font);
            }

            @Override
            public void updateUI() {
                super.updateUI();
                /* we want plus/minus signs to expand/collapse tree nodes */
                final TreeUI ui = getUI();
                if (ui instanceof BasicTreeUI treeUI) {
                    treeUI.setExpandedIcon(IconFactory.expandedIcon(iconHeight));
                    treeUI.setCollapsedIcon(IconFactory.collapsedIcon(iconHeight));
                }
                if (ui instanceof CacheLessMetalTreeUI) {
                    ((CacheLessMetalTreeUI) ui).clearDrawingCache();
                }
            }
        };
        var renderer = delegateView.getCellRenderer() instanceof DefaultTreeCellRenderer
                ? (DefaultTreeCellRenderer) delegateView.getCellRenderer()
                : null;

        // Create a cell editor that denies editing on all nodes except for branch nodes
        delegateView.setCellEditor(new DefaultTreeCellEditor(delegateView, renderer) {
            @Override
            public boolean isCellEditable(EventObject event) {
                if (event == null || event.getSource() != delegateView
                        || !(event instanceof MouseEvent)) {
                    // This pass through is needed and somehow correct
                    return super.isCellEditable(event);
                }
                TreePath path = tree.getPathForLocation(
                    ((MouseEvent) event).getX(),
                    ((MouseEvent) event).getY());
                if (path == null) {
                    return false;
                }
                var last = path.getLastPathComponent();
                var isValidNode = last instanceof GUIBranchNode &&
                        Objects.requireNonNull(((GUIBranchNode) last).getNode(), "No proof node")
                                .parent() != null;
                return isValidNode && super.isCellEditable(event);
            }
        });
        delegateView.setEditable(true);
        Font initialFont = delegateView.getFont();
        if (initialFont == null) {
            // a font is always derived from the current look and feel; fall back to a regular
            // dialog font for the impossible unassigned case
            initialFont = new Font(Font.DIALOG, Font.PLAIN, 12);
        }
        iconHeight = delegateView.getFontMetrics(initialFont).getHeight();
        delegateView.setUI(new CacheLessMetalTreeUI());

        delegateView.getInputMap(WHEN_FOCUSED).getParent()
                .remove(KeyStroke.getKeyStroke(KeyEvent.VK_UP, InputEvent.CTRL_DOWN_MASK));
        delegateView.getInputMap(WHEN_FOCUSED).getParent()
                .remove(KeyStroke.getKeyStroke(KeyEvent.VK_DOWN, InputEvent.CTRL_DOWN_MASK));

        delegateView.setInvokesStopCellEditing(true);
        delegateView.getSelectionModel().setSelectionMode(TreeSelectionModel.SINGLE_TREE_SELECTION);
        treeSelectionListener = new GUITreeSelectionListener();
        delegateView.addTreeSelectionListener(treeSelectionListener);
        delegateView.setScrollsOnExpand(true);
        ToolTipManager.sharedInstance().registerComponent(delegateView);

        MouseListener ml = new MouseAdapter() {
            @Override
            public void mousePressed(MouseEvent e) {
                if (e.isPopupTrigger()) {
                    TreePath selPath = delegateView.getPathForLocation(e.getX(), e.getY());
                    if (selPath != null
                            && (selPath.getLastPathComponent() instanceof GUIProofTreeNode
                                    || selPath.getLastPathComponent() instanceof GUIBranchNode)) {
                        delegateView.setSelectionPath(selPath);
                        JPopupMenu popup =
                            ProofTreePopupFactory.create(ProofTreeView.this, selPath);
                        popup.show(e.getComponent(), e.getX(), e.getY());
                    }
                }
            }

            @Override
            public void mouseReleased(MouseEvent e) {
                mousePressed(e);
            }
        };

        delegateView.addMouseListener(ml);

        NodeInfoVisualizer.addListener(nodeInfoVisListener);
        Config.DEFAULT.addConfigChangeListener(configChangeListener);

        setProofTreeFont();

        // this only has an effect if the row height is set to a constant (see setProofTreeFont())
        delegateView.setLargeModel(true);

        setLayout(new BorderLayout());

        JPanel bottomPanel = new JPanel();
        bottomPanel.setLayout(new BorderLayout());
        proofTreeSearchPanel = new ProofTreeSearchBar(this);
        bottomPanel.add(proofTreeSearchPanel, BorderLayout.SOUTH);

        add(new JScrollPane(delegateView), BorderLayout.CENTER);
        add(bottomPanel, BorderLayout.SOUTH);

        layoutKeYComponent();

        final ActionListener keyboardAction = (ActionEvent e) -> showSearchPanel();

        registerKeyboardAction(keyboardAction, SEARCH_KEY_STROKE,
            WHEN_ANCESTOR_OF_FOCUSED_COMPONENT);

        KeYGuiExtensionFacade.installKeyboardShortcuts(m, this,
            KeYGuiExtension.KeyboardShortcuts.PROOF_TREE_VIEW);

        setMediator(m);

        // The view only listens to the mediator and the proof while its tab is actually
        // showing — a hidden tab costs (almost) nothing. When the tab becomes visible
        // again, activatePanel() catches up.
        addHierarchyListener(e -> {
            if ((e.getChangeFlags() & HierarchyEvent.SHOWING_CHANGED) != 0) {
                if (isShowing()) {
                    activatePanel();
                } else {
                    passivatePanel();
                }
            }
        });
        passivatePanel();
    }

    // ------------------------------------------------------------------- show/hide lifecycle

    /** whether the tab is showing and the listeners are attached */
    private boolean panelActive = true;
    /** whether the proof changed while the tab was hidden */
    private boolean dirtyWhileHidden = false;

    /** minimal listener kept on the proof while hidden, only records "something changed" */
    private final ProofTreeAdapter dirtyListener = new ProofTreeAdapter() {
        @Override
        public void proofExpanded(ProofTreeEvent e) {
            dirtyWhileHidden = true;
        }

        @Override
        public void proofPruned(ProofTreeEvent e) {
            dirtyWhileHidden = true;
        }

        @Override
        public void proofStructureChanged(ProofTreeEvent e) {
            dirtyWhileHidden = true;
        }

        @Override
        public void proofGoalRemoved(ProofTreeEvent e) {
            dirtyWhileHidden = true;
        }
    };

    private void activatePanel() {
        if (panelActive) {
            return;
        }
        panelActive = true;
        register();
        if (proof != null && !proof.isDisposed()) {
            proof.removeProofTreeListener(dirtyListener);
        }

        Proof selected = mediator.getSelectedProof();
        if (selected != proof) {
            dirtyWhileHidden = false;
            setProof(selected);
        } else if (delegateModel != null) {
            // {@code delegateModel} is a field whose refinement is lost across the method calls
            // below; work on a local copy.
            GUIProofTreeModel model = delegateModel;
            if (mediator.isInAutoMode()) {
                // catch up in autoModeStopped, the dirty flag stays set until then
                model.setAttentive(false);
                return;
            }
            if (!model.isAttentive()) {
                model.setAttentive(true);
            }
            if (dirtyWhileHidden) {
                dirtyWhileHidden = false;
                model.updateTree((Node) null);
            }
            makeNodeVisible(mediator.getSelectedNode());
        }
    }

    private void passivatePanel() {
        if (!panelActive) {
            return;
        }
        panelActive = false;
        unregister();
        // work on a local copy so the field refinement survives the model calls below
        Proof currentProof = proof;
        if (currentProof != null && !currentProof.isDisposed()) {
            if (delegateModel != null && delegateModel.isAttentive()) {
                delegateModel.setAttentive(false);
            }
            currentProof.removeProofTreeListener(dirtyListener);
            currentProof.addProofTreeListener(dirtyListener);
        }
    }

    /**
     * @return whether One Step Simplifier nodes are displayed expanded
     */
    public boolean isExpandOSSNodes() {
        return ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .isProofTreeExpandOSSNodes();
    }

    /**
     * Sets whether One Step Simplifier nodes are displayed expanded. The nodes of the displayed
     * branches are expanded, or all nodes are collapsed.
     *
     * @param expandOSSNodes whether One Step Simplifier nodes are displayed expanded
     */
    public void setExpandOSSNodes(boolean expandOSSNodes) {
        ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .setProofTreeExpandOSSNodes(expandOSSNodes);
        if (!expandOSSNodes) {
            // the proofs that are not displayed forget their expanded nodes as well
            for (ProofTreeViewState state : viewStates.values()) {
                state.expansionState().removeIf(ProofTreeExpansionState::isOSSNode);
            }
        }
        if (delegateModel == null || expansionState == null) {
            return;
        }
        if (expandOSSNodes) {
            expansionState.expandOSSNodes();
        } else {
            expansionState.collapseOSSNodes();
        }
    }

    /**
     * @return whether the main branch (normal execution) is inlined into the parent branch
     */
    public boolean isLinearizedMode() {
        return ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .isProofTreeLinearized();
    }

    /**
     * Set whether linearized mode is active. This will automatically refresh the tree.
     *
     * @param linearizedMode whether linearized mode will be active
     */
    public void setLinearizedMode(boolean linearizedMode) {
        boolean isChange = linearizedMode != isLinearizedMode();
        ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .setProofTreeLinearized(linearizedMode);
        GUIProofTreeModel model = delegateModel;
        if (isChange && model != null) {
            model.updateTree(null);
        }
    }

    protected void dispose() throws Throwable {
        Config.DEFAULT.removeConfigChangeListener(configChangeListener);
        NodeInfoVisualizer.removeListener(nodeInfoVisListener);
    }

    private void setProofTreeFont() {
        Font myFont = UIManager.getFont(Config.KEY_FONT_PROOF_TREE);

        /*
         * We set a constant row height for all rows. This increases the performance of JTree, since
         * this way it does have to not calculate the height of each individual row by its content.
         * This is a reasonable optimization since variable row heights are not needed in our case.
         * The greatest benefit is observable when collapsing large branches.
         */
        int rowHeight = 12;
        Font currentFont = delegateView.getFont();
        if (currentFont != null) {
            rowHeight = delegateView.getFontMetrics(currentFont).getHeight();
        }

        if (myFont != null) {
            rowHeight = delegateView.getFontMetrics(myFont).getHeight();
            // set row height before changing the font (since the latter repaints the component)
            delegateView.setRowHeight(rowHeight);

            // convert any FontUIResource to Font, so the font is actually updated
            renderer.setFont(myFont.deriveFont((float) myFont.getSize()));
            delegateView.setFont(myFont.deriveFont((float) myFont.getSize()));
        } else {
            LOGGER.debug("KEY-PROOF_TREE_FONT not available, use standard font.");
            delegateView.setRowHeight(rowHeight);
        }
    }

    private final ProofRenderer renderer = new ProofRenderer();

    public ProofRenderer getRenderer() {
        return renderer;
    }

    /**
     * layout the component
     */
    protected void layoutKeYComponent() {
        delegateView.setCellRenderer(renderer);
        delegateView.putClientProperty("JTree.lineStyle", "Angled");
        delegateView.setVisible(true);
    }

    /**
     * returns the mediator to communicate with the model
     *
     * @return the mediator to communicate with the model
     */
    public KeYMediator getMediator() {
        return mediator;
    }

    /**
     * sets the mediator to communicate with the model
     */
    private void setMediator(KeYMediator m) {
        assert m != null;
        if (mediator != null) {
            unregister();
        }
        mediator = m;
        register();

        Proof selProof = mediator.getSelectedProof();
        if (selProof != null) {
            setProof(selProof);
        }
    }

    private void register() {
        mediator.addKeYSelectionListener(proofListener);
        // This method delegates the request only to the UserInterfaceControl which implements the
        // functionality.
        // No functionality is allowed in this method body!
        mediator.getUI().getProofControl().addAutoModeListener(proofListener);
        mediator.addGUIListener(guiListener);
    }

    private void unregister() {
        mediator.removeKeYSelectionListener(proofListener);
        // This method delegates the request only to the UserInterfaceControl which implements the
        // functionality.
        // No functionality is allowed in this method body!
        mediator.getUI().getProofControl().removeAutoModeListener(proofListener);
        mediator.removeGUIListener(guiListener);
    }

    /**
     * Select the next goal above the currently selected node.
     *
     * @return whether such a goal was found
     */
    public boolean selectAbove() {
        TreePath path = delegateView.getSelectionPath();
        if (path == null) {
            return false;
        }
        int row = delegateView.getRowForPath(path);
        row--;
        while (delegateView.getPathForRow(row) != null) {
            final TreePath tp = delegateView.getPathForRow(row);
            final var treeNode = (GUIAbstractTreeNode) tp.getLastPathComponent();
            final Node guiNode = treeNode.getNode();
            if (guiNode == null) {
                // a tree node always wraps a proof node; skip degenerate entries instead of
                // crashing on {@code parent()} below
                row--;
                continue;
            }
            if (treeNode instanceof GUIBranchNode) {
                Node guiParent = guiNode.parent();
                if (guiParent != null && guiParent.childrenCount() > 1
                        && !delegateView.isExpanded(tp)) {
                    int prevRows = delegateView.getRowCount();
                    delegateView.expandPath(tp);
                    int newRows = delegateView.getRowCount();
                    // search must continue at the end of the just expanded branch!
                    row += (newRows - prevRows);
                    continue;
                }
            }
            if (guiNode.leaf()) {
                mediator.getSelectionModel().setSelectedNode(guiNode);
                return true;
            }
            row--;
        }
        return false;
    }

    /**
     * Select the next goal below the currently selected node.
     *
     * @return whether such a goal was found
     */
    public boolean selectBelow() {
        TreePath path = delegateView.getSelectionPath();
        if (path == null) {
            return false;
        }
        int row = delegateView.getRowForPath(path);
        row++;
        while (delegateView.getPathForRow(row) != null) {
            TreePath tp = delegateView.getPathForRow(row);
            var treeNode = (GUIAbstractTreeNode) tp.getLastPathComponent();
            final Node guiNode = treeNode.getNode();
            if (guiNode == null) {
                // a tree node always wraps a proof node; skip degenerate entries instead of
                // crashing on {@code parent()} below
                row++;
                continue;
            }
            if (treeNode instanceof GUIBranchNode) {
                Node guiParent = guiNode.parent();
                if (guiParent != null && guiParent.childrenCount() > 1
                        && !delegateView.isExpanded(tp)) {
                    delegateView.expandPath(tp);
                }
            }
            if (guiNode.leaf()) {
                mediator.getSelectionModel().setSelectedNode(guiNode);
                return true;
            }
            row++;
        }
        return false;
    }

    /**
     * sets up the proof tree view if a proof has been loaded
     *
     * @param p the Proof that has been loaded
     */
    private void setProof(@Nullable Proof p) {
        if (proof == p) {
            return; // proof is already loaded
        }

        Proof oldProof = proof;
        GUIProofTreeModel oldModel = delegateModel;
        ProofTreeExpansionState oldExpansionState = expansionState;
        if (oldProof != null && oldModel != null && oldExpansionState != null) {
            // save old view state
            JScrollPane scroller = findScrollPane();
            oldExpansionState.disconnect();
            int scrollState = scroller == null ? 0 : scroller.getVerticalScrollBar().getValue();
            ProofTreeViewState memorizeProofTreeViewState = new ProofTreeViewState(
                oldModel, oldExpansionState.copyState(), delegateView.getSelectionPath(),
                scrollState);
            viewStates.put(oldProof, memorizeProofTreeViewState);
            oldModel.unregister();
            oldModel.removeTreeModelListener(proofTreeSearchPanel);
        }

        proof = p;

        if (proof != null) {
            ProofTreeViewState memorizedState = viewStates.get(proof);

            if (memorizedState == null) {
                memorizedState = new ProofTreeViewState(new GUIProofTreeModel(proof),
                    Collections.emptyList(), null, 0);
            }

            final GUIProofTreeModel newModel = memorizedState.model;
            final ProofTreeExpansionState newExpansionState =
                new ProofTreeExpansionState(delegateView, memorizedState.expansionState);
            delegateModel = newModel;
            expansionState = newExpansionState;
            newModel.addTreeModelListener(proofTreeSearchPanel);
            newModel.register();
            dropSelectionSilently();
            delegateView.setModel(newModel);
            delegateView.expandRow(0);

            // Save expansion state to restore:
            // since TreePaths are not valid after refreshing the filter, we need to store the
            // row indices
            List<Integer> rowsToExpand = new ArrayList<>();
            for (TreePath tp : newExpansionState) {
                rowsToExpand.add(delegateView.getUI().getRowForPath(delegateView, tp));
            }
            Collections.sort(rowsToExpand);

            // apply the filters selected in the view settings
            newModel.restoreFilters();

            // restore selection
            final TreePath selectionPath = currentPath(memorizedState.selectionPath);
            if (selectionPath != null) {
                delegateView.setSelectionPath(selectionPath);
                delegateView.scrollPathToVisible(selectionPath);
            } else {
                if (mediator.getSelectedProof() == proof && mediator.getSelectedNode() != null) {
                    makeNodeVisible(mediator.getSelectedNode());
                } else {
                    // new proof with not yet selected node, select initial node
                    delegateView.setSelectionRow(1);
                }
            }

            // Expand previously visible rows.
            for (int i : rowsToExpand) {
                delegateView.expandRow(i);
            }

            // Restore previous scroll position.
            JScrollPane scroller = findScrollPane();
            Integer scrollState = memorizedState.scrollState;
            if (scrollState != null && scroller != null) {
                scroller.getVerticalScrollBar().setValue(scrollState);
            }
        } else {
            delegateModel = null;
            dropSelectionSilently();
            delegateView
                    .setModel(new DefaultTreeModel(new DefaultMutableTreeNode("No proof loaded.")));
            expansionState = null;
        }
        proofTreeSearchPanel.reset();
    }

    /**
     * @param path a path of an earlier state of the tree model, may be {@code null}
     * @return the path to the same proof node in the current state of the tree model,
     *         {@code null} if there is none
     */
    private @Nullable TreePath currentPath(@Nullable TreePath path) {
        if (path == null || !(path.getLastPathComponent() instanceof GUIAbstractTreeNode old)) {
            return null;
        }
        final Node n = old.getNode();
        if (n == null || !isInProof(n)) {
            return null;
        }
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return null;
        }
        final GUIAbstractTreeNode node = model.getProofTreeNode(n);
        if (old instanceof GUIBranchNode && node.findBranchStart(n) == n) {
            return new TreePath(node.findBranch(n).getPath());
        }
        final TreePath nodePath = new TreePath(node.getPath());
        if (old instanceof GUIOneStepChildTreeNode oldChild) {
            // the step of the One Step Simplifier is a child of the node
            for (int i = 0; i < node.getChildCount(); i++) {
                if (node.getChildAt(i) instanceof GUIOneStepChildTreeNode child
                        && child.getRuleApp() == oldChild.getRuleApp()) {
                    return nodePath.pathByAddingChild(child);
                }
            }
        }
        return nodePath;
    }

    /**
     * @return whether the node is still part of the displayed proof. A pruned node is not.
     */
    private boolean isInProof(Node n) {
        Node top = n;
        Node parent = top.parent();
        while (parent != null) {
            top = parent;
            parent = top.parent();
        }
        return proof != null && top == proof.root();
    }

    /**
     * Returns the {@link JScrollPane} that contains this view, or {@code null} when the view is
     * not (yet) placed inside a scroll pane.
     */
    private @Nullable JScrollPane findScrollPane() {
        Component firstParent = delegateView.getParent();
        if (firstParent != null && firstParent.getParent() instanceof JScrollPane pane) {
            return pane;
        }
        return null;
    }

    /**
     * Drops the current selection without firing selection events. {@code JTree.setModel} clears
     * the selection, which makes the tree UI measure -- and thereby render -- the previously
     * selected paths. Those nodes belong to the outgoing model, whose proof may already have been
     * disposed while this tab was hidden (the view deliberately stops listening then), so touching
     * them fails. Swapping in a fresh selection model forgets the stale paths without ever
     * rendering them.
     */
    private void dropSelectionSilently() {
        final TreeSelectionModel freshSelection = new DefaultTreeSelectionModel();
        freshSelection.setSelectionMode(delegateView.getSelectionModel().getSelectionMode());
        delegateView.setSelectionModel(freshSelection);
    }

    public void removeProofs(Proof[] ps) {
        for (final Proof p : ps) {
            // remove (indirect) references to proofs from view states and delegateModel
            // when abandoning one
            final ProofTreeViewState state = viewStates.remove(p);
            if (state != null) {
                state.model.clear();
            }
            if (p == proof && delegateModel != null) {
                delegateModel.clear();
            }
            mediator.getCurrentlyOpenedProofs().remove(p);
        }
    }

    /**
     * moves the scope of the tree view to the given node so that it is visible
     */
    public void makeNodeVisible(@Nullable Node n) {
        if (n == null) {
            return;
        }
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return;
        }
        final GUIAbstractTreeNode node = model.getProofTreeNode(n);
        if (node == null) {
            return;
        }

        TreeNode[] obs = node.getPath();

        if (n.sequent() != mediator.getSelectionModel().getSelectedSequent()) {
            // in this case we have to select a child of an OSS node
            ArrayList<TreeNode> pathToOSSChild = new ArrayList<>();
            pathToOSSChild.addAll(Arrays.asList(obs));
            for (int i = 0; i < node.getChildCount(); i++) {
                if (node.getChildAt(i) instanceof GUIOneStepChildTreeNode ossChild) {
                    if (ossChild.getRuleApp() == mediator.getSelectionModel()
                            .getSelectedRuleApp()) {
                        pathToOSSChild.add(ossChild);
                        break;
                    }
                }
            }
            obs = pathToOSSChild.toArray(new TreeNode[0]);
        }

        TreePath tp = new TreePath(obs);
        treeSelectionListener.ignoreChange = true;
        delegateView.getSelectionModel().setSelectionPath(tp);
        delegateView.scrollPathToVisible(tp);
        delegateView.validate();
        // scrollPathToVisible scrolls the viewport via its (blit) scroll mode; together with
        // validate() - which only re-lays-out, it does not repaint - this can leave stale pixels
        // behind: ghost or horizontally shifted rows that clear only once the scrollbar is dragged
        // by hand. This is most visible after auto mode, when the tree caught up with many nodes at
        // once. Repaint the viewport so the final state is drawn correctly.
        Container viewport = delegateView.getParent();
        if (viewport != null) {
            viewport.repaint();
        }
        treeSelectionListener.ignoreChange = false;
    }

    protected void makeNodeExpanded(Node n) {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return;
        }
        GUIAbstractTreeNode node = model.getProofTreeNode(n);
        if (node == null) {
            return;
        }
        TreeNode[] obs = node.getPath();
        TreePath tp = new TreePath(obs);
        delegateView.makeVisible(tp);
    }

    /**
     * Collapse all subtrees that are closed
     */
    protected void collapseClosedNodes() {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return;
        }
        final Object root = model.getRoot();
        if (root != null) {
            collapseClosedNodesHelp(new TreePath(root));
        }
    }

    private void collapseClosedNodesHelp(TreePath path) {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return;
        }
        if (!delegateView.isExpanded(path)) {
            return;
        }

        Object node = path.getLastPathComponent();

        if (node instanceof GUIBranchNode branchNode) {
            Node branchNodeData = branchNode.getNode();
            if (branchNodeData != null && branchNodeData.isClosed()) {
                delegateView.collapsePath(path);
                return;
            }
        }

        for (int count = model.getChildCount(node), i = 0; i < count; i++) {
            Object child = model.getChild(node, i);
            if (child != null && !model.isLeaf(child)) {
                collapseClosedNodesHelp(path.pathByAddingChild(child));
            }
        }
    }

    /**
     * Collapse all branches which are not below <tt>path</tt>
     */
    protected void collapseOthers(TreePath path) {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return;
        }
        final Object root = model.getRoot();
        if (root != null) {
            collapseOthersHelp(new TreePath(root), path);
        }
    }

    private void collapseOthersHelp(TreePath start, TreePath stop) {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return;
        }
        if (!delegateView.isExpanded(start) || start.equals(stop)) {
            return;
        }

        Object node = start.getLastPathComponent();

        if (node instanceof GUIBranchNode && !start.isDescendant(stop)) {
            delegateView.collapsePath(start);
            return;
        }

        for (int count = model.getChildCount(node), i = 0; i < count; i++) {
            Object child = model.getChild(node, i);
            if (child != null && !model.isLeaf(child)) {
                collapseOthersHelp(start.pathByAddingChild(child), stop);
            }
        }
    }

    /**
     * Selects the given Branchnode in the ProofTreeView and displays the first child in the main
     * view.
     */
    @Nullable
    TreePath selectBranchNode(@Nullable GUIBranchNode node) {
        if (node == null) {
            return null;
        }
        Node branchNode = node.getNode();
        if (branchNode == null) {
            // a GUI branch node always wraps a proof node; the previous code crashed with an
            // NPE inside the selection model in this impossible state
            throw new NullPointerException("Branch node without an associated proof node.");
        }
        proofListener.ignoreNodeSelectionChange = true;
        mediator.getSelectionModel().setSelectedNode(branchNode);
        proofListener.ignoreNodeSelectionChange = false;
        return new TreePath(node.getPath());
    }

    public void showSearchPanel() {
        proofTreeSearchPanel.setVisible(true);
    }

    public void showGotoNodeDialog() {
        // Build a combined dialog that allows direct input of a node number and shows all nodes
        // annotated with notes in a JList. If there are no notes, show the explanatory message.

        final var currentProof = mediator != null ? mediator.getSelectedProof() : null;
        if (currentProof == null) {
            // the dialog needs a loaded proof; the previous code crashed with an NPE here
            JOptionPane.showMessageDialog(this, "No proof loaded.", "Go to proof node",
                JOptionPane.ERROR_MESSAGE);
            return;
        }
        final Node currentProofRoot = currentProof.root();
        if (currentProofRoot == null) {
            // a loaded proof always has a root; be defensive to keep the iteration below safe
            JOptionPane.showMessageDialog(this, "The proof has no root node.", "Go to proof node",
                JOptionPane.ERROR_MESSAGE);
            return;
        }

        // Top: input panel for direct node number entry (keeps existing functionality)
        final var inputLabel = new JLabel("Node number:");
        final var inputField = new JTextField();
        inputField.setColumns(10);
        final var inputPanel = new JPanel(new BorderLayout(8, 0));
        inputPanel.add(inputLabel, BorderLayout.WEST);
        inputPanel.add(inputField, BorderLayout.CENTER);

        // Center: either noted-nodes list or explanatory message
        final JComponent centerComponent;
        final JList<Node> notedList;
        // Collect nodes with notes (global)
        final java.util.List<Node> notedNodes = new ArrayList<>();
        for (Iterator<Node> it = currentProofRoot.subtreeIterator(); it.hasNext();) {
            final Node n = it.next();
            final String notes = n.getNodeInfo().getNotes();
            if (notes != null) {
                notedNodes.add(n);
            }
        }
        notedNodes.sort(Comparator.comparingInt(Node::serialNr));

        if (!notedNodes.isEmpty()) {
            notedList = new JList<>(notedNodes.toArray(new Node[0]));
            notedList.setVisibleRowCount(Math.min(8, notedNodes.size()));
            notedList.setSelectionMode(ListSelectionModel.SINGLE_SELECTION);
            // Custom renderer: "<serial>: <ruleName>" on first line, first line of note below
            notedList.setCellRenderer(new DefaultListCellRenderer() {
                @Override
                public Component getListCellRendererComponent(JList<?> list,
                        @Nullable Object value, int index, boolean isSelected,
                        boolean cellHasFocus) {
                    final Component c = super.getListCellRendererComponent(list, value, index,
                        isSelected, cellHasFocus);
                    if (value instanceof Node n) {
                        final var app = n.getAppliedRuleApp();
                        final String ruleName = app != null
                                ? app.rule().name().toString()
                                : "Root";
                        String note = n.getNodeInfo().getNotes();
                        if (note == null)
                            note = "";
                        int nl = note.indexOf('\n');
                        final String firstLine = nl >= 0 ? note.substring(0, nl) : note;
                        // Limit overly long lines for display
                        final String firstLineShort = firstLine.length() > 40
                                ? firstLine.substring(0, 40) + " …"
                                : firstLine;
                        // Use simple HTML for two-line display
                        final String html = "<html><b>" + n.serialNr() + ": "
                            + LogicPrinter.escapeHTML(ruleName, true)
                            + "</b><br>" + LogicPrinter.escapeHTML(firstLineShort, true);
                        ((JLabel) c).setText(html);
                        c.setFont(UIManager.getFont("TextArea.font"));
                        ((JLabel) c).setIcon(IconFactory.editFile(16));
                    }
                    return c;
                }
            });
            centerComponent = new JScrollPane(notedList);
        } else {
            notedList = null;
            final var info = new JLabel(
                "<html>Nodes that have been bookmarked using<br>" +
                    "the node context menu will be listed here.</html>");
            info.setFont(UIManager.getFont("TextArea.font"));
            centerComponent = info;
            centerComponent.setBorder(
                BorderFactory.createEmptyBorder(6, 0, 0, 0));
        }

        final var panel = new JPanel(new BorderLayout(0, 8));
        panel.add(inputPanel, BorderLayout.NORTH);
        panel.add(centerComponent, BorderLayout.CENTER);

        final var optionPane = new JOptionPane(panel, JOptionPane.PLAIN_MESSAGE,
            JOptionPane.OK_CANCEL_OPTION, IconFactory.GOTO_NODE.get(IconFactory.DEFAULT_SIZE));
        final var dialog = optionPane.createDialog(this, "Go to proof node");

        // Ensure the input field has focus once the dialog is shown
        dialog.addWindowFocusListener(new WindowAdapter() {
            @Override
            public void windowGainedFocus(WindowEvent e) {
                inputField.requestFocusInWindow();
            }
        });

        // Allow double-click on a list entry to immediately jump and close the dialog
        if (notedList != null) {
            notedList.addMouseListener(new MouseAdapter() {
                @Override
                public void mouseClicked(MouseEvent e) {
                    final Node sel = notedList.getSelectedValue();
                    if (sel != null) {
                        if (e.getClickCount() == 2) {
                            mediator.getSelectionModel().setSelectedNode(sel);
                            dialog.dispose();
                        }
                        if (e.getClickCount() == 1) {
                            inputField.setText(Integer.toString(sel.serialNr()));
                        }
                    }
                }
            });
        }

        inputField.requestFocus();
        dialog.setVisible(true);

        final Object chosen = optionPane.getValue();
        if (!(chosen instanceof Integer) || ((Integer) chosen) != JOptionPane.OK_OPTION) {
            return; // cancelled or closed
        }

        // OK pressed: prefer list selection; otherwise parse number field
        if (notedList != null) {
            final Node sel = notedList.getSelectedValue();
            if (sel != null) {
                mediator.getSelectionModel().setSelectedNode(sel);
                return;
            }
        }

        inputField.requestFocus();
        final String nodeStr = inputField.getText();
        if (nodeStr != null && !nodeStr.isEmpty()) {
            try {
                int serialNr = Integer.parseUnsignedInt(nodeStr);
                if (!getMediator().getSelectionModel().setSelectedNodeBySerialNr(serialNr)) {
                    JOptionPane.showMessageDialog(this, "Node not found: " + nodeStr,
                        "Error", JOptionPane.ERROR_MESSAGE);
                }
            } catch (NumberFormatException ex) {
                JOptionPane.showMessageDialog(this, "Invalid node number: " + nodeStr,
                    "Error", JOptionPane.ERROR_MESSAGE);
            }
        }
    }

    /**
     * Expands all currently visible nodes. Used by the collapsing search to reveal the (few)
     * surviving matching nodes after the tree has been filtered down to them.
     */
    void expandFilteredTree() {
        ProofTreeExpansionState.expandAll(delegateView,
            ProofTreePopupFactory.ossPathFilter(isExpandOSSNodes()));
    }

    /**
     * Re-selects the currently selected proof node in the tree. Used by the collapsing search to
     * restore a valid selection after it removed the filter and rebuilt the tree (the rebuild
     * drops the selection, which other actions such as the view filters rely on).
     */
    void selectCurrentNodeInTree() {
        if (mediator != null) {
            makeNodeVisible(mediator.getSelectedNode());
        }
    }

    @Override
    public @NonNull String getTitle() {
        return "Proof";
    }

    @Override
    public Icon getIcon() {
        return IconFactory.PROOF_TREE.get(IconFactory.DEFAULT_SIZE);
    }

    @Override
    public @NonNull JComponent getComponent() {
        return this;
    }

    public boolean setFilter(ProofTreeViewFilter filter, boolean selected) {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return false;
        }

        TreePath selectedPath = delegateView.getSelectionPath();

        if (selectedPath == null) {
            return false;
        }

        // Save expansion state to restore.
        List<TreePath> rowsToExpand = expansionState == null
                ? new ArrayList<>()
                : new ArrayList<>(expansionState);

        final TreePath branch;
        final Node invokedNode;

        final var lastPathComponent = selectedPath.getLastPathComponent();
        if (lastPathComponent instanceof GUIProofTreeNode guiNode) {
            branch = selectedPath.getParentPath();
            invokedNode = guiNode.getNode();
        } else {
            branch = selectedPath;
            invokedNode = ((GUIAbstractTreeNode) lastPathComponent).getNode();
        }

        if (invokedNode == null) {
            // impossible for real tree entries: the tree would have no node to filter on
            return false;
        }

        model.setFilter(filter, selected);

        if (lastPathComponent instanceof GUIOneStepChildTreeNode) {
            // the tree nodes of the selected path have been replaced
            final TreePath current = currentPath(selectedPath);
            selectedPath = current != null ? current : selectedPath;
        } else if (!filter.global() && branch == selectedPath) {
            selectedPath = getPathForBranchNode(invokedNode, selectedPath);
        } else if (branch == selectedPath) {
            final Node parentNode = invokedNode.parent();
            if (!selected || parentNode == null
                    || model.getProofTreeNode(parentNode)
                            .findInlinedChild(parentNode) != invokedNode) {
                selectedPath = getPathForBranchNode(invokedNode, selectedPath);
            }
        } else {
            final GUIAbstractTreeNode invokedTreeNode = model.getProofTreeNode(invokedNode);
            selectedPath = new TreePath(invokedTreeNode.getPath());
        }

        delegateView.setSelectionPath(selectedPath);
        delegateView.scrollPathToVisible(selectedPath);

        // Expand previously visible rows.
        for (TreePath tp : rowsToExpand) {
            TreePath newTp = delegateView.getPathForRow(0);
            for (int i = 1; i < tp.getPathCount(); i++) {
                if (tp.getPathComponent(i) instanceof GUIBranchNode pathComp) {
                    final Node n = pathComp.getNode();
                    final String branchLabel =
                        n == null ? null : n.getNodeInfo().getBranchLabel();
                    if (n != null && branchLabel != null) {
                        newTp = newTp.pathByAddingChild(model.getBranchNode(n, branchLabel));
                    }
                }
            }
            delegateView.expandPath(newTp);
        }
        return true;
    }

    /**
     * if invoked node is modelled as branch node, select the branch node
     *
     * @param invokedNode the selected node in the proof
     * @param defaultPath the {@link TreePath} to be returned if the invokedNode does not have an
     *        associated branch node
     * @return the path to the branch node if available otherwise {@code defaultPath}
     */
    private TreePath getPathForBranchNode(Node invokedNode, TreePath defaultPath) {
        GUIProofTreeModel model = delegateModel;
        if (model == null) {
            return defaultPath;
        }
        if (model.getRoot() instanceof GUIBranchNode rootNode) {
            final TreeNode node = rootNode.findBranch(invokedNode);
            if (node instanceof GUIBranchNode childAsBranchNode &&
                    !(defaultPath.getLastPathComponent() instanceof GUIOneStepChildTreeNode)) {
                final TreePath branchPath = selectBranchNode(childAsBranchNode);
                if (branchPath != null) {
                    return branchPath;
                }
            }
        }
        return defaultPath;
    }

    @Override
    public @NonNull Collection<CAction> getTitleCActions() {
        return List.of(ProofTreeSettingsMenuFactory.create(this));
    }

    public @Nullable GUIProofTreeModel getDelegateModel() {
        return delegateModel;
    }
    // INNER CLASSES

    // to prevent memory leaks
    private static class CacheLessMetalTreeUI extends MetalTreeUI {

        public void clearDrawingCache() {
            drawingCache.clear();
        }
    }

    // listens to gui events
    class GUIProofTreeGUIListener implements GUIListener, java.io.Serializable {

        private static final long serialVersionUID = 4224100114740308297L;

        /**
         * invoked if a frame that wants modal access is opened
         */
        @Override
        public void modalDialogOpened(EventObject e) {
            delegateView.setEnabled(false);
        }

        /**
         * invoked if a frame that wants modal access is closed
         */
        @Override
        public void modalDialogClosed(EventObject e) {
            delegateView.setEnabled(true);
        }

        @Override
        public void shutDown(EventObject e) {

        }
    }

    class GUIProofTreeProofListener
            implements AutoModeListener, KeYSelectionListener {

        // hack to select Nodes without changing the selection of delegateView
        private boolean ignoreNodeSelectionChange = false;
        /**
         * node of the last known current goal
         */
        private @Nullable Node lastGoalNode;

        /**
         * makes selected node visible of lastGoalNode
         */
        public void makeSelectedNodeVisible(@Nullable Node selectedNode) {
            if (selectedNode != null) {
                if (proof != selectedNode.proof()) {
                    return;
                }
                lastGoalNode = selectedNode;
            }

            makeNodeVisible(lastGoalNode);
            delegateView.validate();
        }

        /**
         * focused node has changed
         */
        @Override
        public synchronized void selectedNodeChanged(KeYSelectionEvent<Node> e) {
            if (!ignoreNodeSelectionChange) {
                ThreadUtilities.invokeOnEventQueue(
                    () -> makeSelectedNodeVisible(mediator.getSelectedNode()));
            }
        }

        /**
         * the selected proof has changed (e.g. a new proof has been loaded)
         */
        @Override
        public synchronized void selectedProofChanged(KeYSelectionEvent<Proof> e) {
            LOGGER.debug("ProofTreeView: initialize with new proof");
            ThreadUtilities.invokeOnEventQueue(() -> {
                lastGoalNode = null;
                setProof(e.getSource().getSelectedProof());
                delegateView.validate();
            });
        }

        /**
         * invoked if automatic application of rules has started
         */
        @Override
        public synchronized void autoModeStarted(ProofEvent e) {
            GUIProofTreeModel model = delegateModel;
            if (model == null) {
                LOGGER.debug("delegateModel is null");
                return;
            }
            if (e.getSource() != proof) {
                // Auto mode on a proof this view does not display, e.g. an auxiliary side proof
                // of the information-flow macros (see #3713). Overwriting modifiedSubtrees with
                // the foreign proof's goals would feed its nodes into the displayed proof's tree
                // model in autoModeStopped.
                return;
            }

            // save goals on which the prover may work
            modifiedSubtrees = e.getSource().openGoals().map(Goal::node);

            if (model.isAttentive()) {
                mediator.removeKeYSelectionListener(proofListener);
            }
            model.setAttentive(false);
        }

        /**
         * invoked if automatic application of rules has stopped
         */
        @Override
        public synchronized void autoModeStopped(ProofEvent e) {
            Proof selectedProof = mediator.getSelectedProof();
            if (selectedProof == null) {
                return; // no proof (yet)
            }
            delegateView.removeTreeSelectionListener(treeSelectionListener);
            setProof(selectedProof);
            GUIProofTreeModel model = delegateModel;
            if (model == null) {
                // setProof always installs a model for a non-null proof; a missing model here is
                // an inconsistent state in which the previous code crashed with an NPE.
                throw new NullPointerException("No proof tree model after proof selection.");
            }
            if (modifiedSubtrees != null) {
                final List<Node> changed = new ArrayList<>();
                for (final Node n : modifiedSubtrees) {
                    // skip nodes of other proofs: the displayed proof may have changed since the
                    // subtrees were recorded in autoModeStarted (see #3713)
                    if (n.proof() == selectedProof
                            && selectedProof.openGoals().filter(g -> g.node() == n).isEmpty()) {
                        changed.add(n);
                    }
                }
                if (changed.size() > MAX_PARTIAL_TREE_UPDATES) {
                    // update whole tree
                    model.updateTree(null);
                } else {
                    // update only affected subtrees
                    for (final Node n : changed) {
                        model.updateTree(n);
                    }
                }
            }
            if (!model.isAttentive()) {
                model.setAttentive(true);
            }
            if (dirtyWhileHidden) {
                // the tab was (re-)activated while the strategy was running
                dirtyWhileHidden = false;
                model.updateTree((Node) null);
            }
            mediator.addKeYSelectionListenerChecked(proofListener);
            makeSelectedNodeVisible(mediator.getSelectedNode());
            delegateView.addTreeSelectionListener(treeSelectionListener);
            delegateView.validate();
            modifiedSubtrees = null;
        }
    }

    class GUITreeSelectionListener implements TreeSelectionListener, java.io.Serializable {
        /**
         *
         */
        private static final long serialVersionUID = 1417544836006726419L;
        // hack to reduce duplicated repaints
        public boolean ignoreChange = false;

        @Override
        public void valueChanged(TreeSelectionEvent e) {
            if (ignoreChange) {
                return;
            }
            if (e.getNewLeadSelectionPath() == null) {
                return;
            }
            // catching ClassCastException occurring when clicking on
            // "No proof loaded"
            if (!(e.getNewLeadSelectionPath()
                    .getLastPathComponent() instanceof GUIAbstractTreeNode treeNode)) {
                return;
            }

            TreePath newTP = e.getNewLeadSelectionPath();

            Node selectedTreeNode = treeNode.getNode();
            if (selectedTreeNode == null || selectedTreeNode.proof().isDisposed()) {
                // a tree node always wraps a proof node; a {@code null} node or disposed proof
                // means the tree is no longer valid, rebuild it
                setProof(null);
                return;
            }

            if (treeNode instanceof GUIBranchNode) {
                newTP = selectBranchNode((GUIBranchNode) treeNode);
            } else {
                Node node = selectedTreeNode;
                Goal selected = proof == null ? null : proof.getOpenGoal(node);
                if (selected != null) {
                    mediator.goalChosen(selected);
                } else if (treeNode instanceof GUIOneStepChildTreeNode ossNode) {
                    // One Step Simplifier child node: show a sequent modified to include
                    // the transformed formula
                    var pio = ossNode.getRuleApp().posInOccurrence();
                    var ossParentNode = ((GUIProofTreeNode) ossNode.getParent());
                    Node ossParentNodeData = ossParentNode.getNode();
                    if (ossParentNodeData == null || pio == null) {
                        return;
                    }
                    var newSequent = ossParentNodeData.sequent();
                    var modifiedSequent = newSequent
                            .replaceFormula(ossNode.getFormulaNr(),
                                pio.sequentFormula())
                            .sequent();
                    mediator.getSelectionModel().setSelectedSequentAndRuleApp(
                        ossParentNodeData, modifiedSequent, ossNode.getRuleApp());
                } else {
                    mediator.nonGoalNodeChosen(node);
                }
            }
            // ensure the proper node is selected in the tree
            if (newTP != null && !newTP.equals(e.getNewLeadSelectionPath())) {
                ignoreChange = true;
                delegateView.setSelectionPath(newTP);
                ignoreChange = false;
            }
        }
    }

    private static @Nullable String renderTooltip(Style.Tooltip tooltip, Services services) {
        String title = tooltip.getTitle();
        List<Style.Tooltip.Fragment> fragments = tooltip.getAdditionalInfos();
        boolean titleEmpty = title == null || title.isEmpty();

        if (fragments.isEmpty() && titleEmpty) {
            return null;
        }

        var result = new StringBuilder();
        result.append("<html>");

        if (!titleEmpty) {
            result.append(title);
        }

        boolean first = titleEmpty;
        for (Style.Tooltip.Fragment fragment : fragments) {
            if (first) {
                first = false;
            } else {
                result.append("<hr>");
            }
            result.append("<b>").append(fragment.key).append("</b>:");
            if (fragment.block) {
                result.append("<br>");
            } else {
                result.append(" ");
            }
            if (fragment.value instanceof final PosInOccurrence pio) {
                String on = LogicPrinter.quickPrintTerm((JTerm) pio.subTerm(), services);
                result.append(LogicPrinter.escapeHTML(cutIfTooLong(on), true));
            } else {
                result.append(fragment.value);
            }
        }
        result.append("</html>");
        return result.toString();
    }

    private static String cutIfTooLong(String str) {
        return cutAfterNLines(str,
            ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings().getMaxTooltipLines());
    }

    private static String cutAfterNLines(final String str, final int maxLines) {
        final String newLine = "\n";
        int idx = 0;
        int lines = 1;
        while (lines <= maxLines && (idx = str.indexOf(newLine, idx)) != -1) {
            lines++;
            idx += newLine.length();
        }
        return idx == -1 ? str : str.substring(0, idx) + " ...";
    }

    /**
     * Renderer responsible for showing a single node of the proof tree.
     */
    public class ProofRenderer extends DefaultTreeCellRenderer {
        private final List<Styler<GUIAbstractTreeNode>> stylers = new LinkedList<>();

        /**
         * The method reference below binds {@code this} while the renderer is still under
         * initialization (EISOP initialization check); safe here since {@link #render} is only
         * invoked after construction completes, suppressed with a scoped key.
         */
        @SuppressWarnings("methodref.receiver.bound.invalid")
        public ProofRenderer() {
            stylers.add(this::render);
        }

        public void add(Styler<GUIAbstractTreeNode> guiAbstractTreeNodeStyler) {
            stylers.addFirst(guiAbstractTreeNodeStyler);
        }

        private void render(Style style, GUIAbstractTreeNode node) {
            if (node instanceof GUIBranchNode) {
                renderBranch(style, (GUIBranchNode) node);
            } else if (node instanceof GUIOneStepChildTreeNode) {
                renderOneStepSimplification(style, (GUIOneStepChildTreeNode) node);
            } else {
                Node nodeData = node.getNode();
                if (nodeData != null && nodeData.leaf()) {
                    renderLeaf(style, node);
                } else {
                    renderNonLeaf(style, node);
                }
            }
            checkNotes(style, node);
        }

        private void renderBranch(Style style, GUIBranchNode node) {
            Style.Tooltip tooltip = style.tooltip;
            if (tooltip == null) {
                tooltip = new Style.Tooltip();
                style.tooltip = tooltip;
            }
            style.icon = getIcon();

            var text = style.text();
            // Elide text and move it to additional info
            // This does not influence the search since it does not use the text
            if (text.length() > 60) {
                style.setText(text.substring(0, 60) + "...");
                tooltip.setTitle(text);
            }

            if (node.isClosed()) {
                // all goals below this node are closed
                style.icon = IconFactory.provedFolderIcon(iconHeight);
            } else {
                Node nodeData = node.getNode();
                if (nodeData != null && hasLinkedGoalBelow(nodeData)) {
                    // Some open goal below this branch is linked -> linked-folder icon.
                    // (DS: marks a "folder" as linked if it has at least one linked child.)
                    style.icon = IconFactory.linkedFolderIcon(iconHeight);
                }
            }
        }

        /**
         * Whether some open goal below {@code branchRoot} is linked (controls the linked-folder
         * icon).
         *
         * <p>
         * Stock KeY answered this with a breadth-first search over the branch's <em>entire
         * subtree</em>, calling the linear-scan {@link Proof#getOpenGoal(Node)} on every visited
         * node -- i.e. O(subtree x openGoals) per branch, re-run on every repaint. On large proofs
         * that turned tree painting into billions of operations and made the GUI sluggish. Instead
         * we iterate the proof's open goals (far fewer than a big subtree) and only walk ancestors
         * for the linked ones; the {@code isLinked()} pre-check short-circuits entirely in the
         * common case where no goal is linked.
         */
        private boolean hasLinkedGoalBelow(Node branchRoot) {
            if (proof == null) {
                return false;
            }
            for (final Goal g : proof.openGoals()) {
                if (g.isLinked() && isSelfOrAncestor(branchRoot, g.node())) {
                    return true;
                }
            }
            return false;
        }

        /**
         * Whether {@code ancestor} equals {@code descendant} or is one of its transitive parents.
         */
        private static boolean isSelfOrAncestor(Node ancestor, Node descendant) {
            for (Node n = descendant; n != null; n = n.parent()) {
                if (n == ancestor) {
                    return true;
                }
            }
            return false;
        }

        private void renderLeaf(Style style, GUIAbstractTreeNode node) {
            Node leaf = node.getNode();
            if (leaf == null) {
                return;
            }
            Style.Tooltip tooltip = style.tooltip;
            if (tooltip == null) {
                tooltip = new Style.Tooltip();
                style.tooltip = tooltip;
            }
            // getOpenGoal is a linear scan of all open goals; a closed leaf has none, so skip it
            // there (equivalent result) instead of scanning on every closed leaf we paint.
            Goal goal = leaf.isClosed() ? null
                    : proof == null ? null : proof.getOpenGoal(leaf);
            String toolTipText;

            if (goal == null || leaf.isClosed()) {
                ClosedBy c = leaf.lookup(ClosedBy.class);
                if (c != null) {
                    style.icon = IconFactory.keyCachedClosed(iconHeight, iconHeight);
                } else {
                    style.icon = IconFactory.keyHoleClosed(iconHeight);
                }
                style.foreground = DARK_GREEN_COLOR.get();
                toolTipText = "A closed goal";
                if (c != null) {
                    toolTipText += " (by reference to other proof)";
                }
            } else if (goal.isLinked()) {
                style.foreground = PINK_COLOR.get();
                style.icon = IconFactory.keyHoleLinked(20, 20);
                toolTipText = "Linked goal - no automatic rule application";
            } else if (leaf.lookup(ClosedBy.class) != null) {
                style.foreground = DARK_GREEN_COLOR.get();
                style.icon = IconFactory.keyCachedClosed(iconHeight, iconHeight);
                toolTipText = "Cached goal - reference to another proof";
            } else if (!goal.isAutomatic()) {
                style.foreground = ORANGE_COLOR.get();
                style.icon = IconFactory.keyHoleInteractive(20, 20);
                toolTipText = "Interactive goal - no automatic rule application";
            } else {
                style.foreground = DARK_RED_COLOR.get();
                style.icon = IconFactory.keyHole(20, 20);
                toolTipText = "An open goal";
            }
            String notes = leaf.getNodeInfo().getNotes();
            if (notes != null) {
                tooltip.addNotes(notes);
            }
            if (leaf.getNodeInfo().isUselessApplication()) {
                tooltip.addAdditionalInfo("Analysis", "Not required to close proof", false);
            }
            tooltip.setTitle(toolTipText);
        }

        private void renderNonLeaf(Style style, GUIAbstractTreeNode treeNode) {
            Node node = treeNode.getNode();
            if (node == null) {
                return;
            }
            Style.Tooltip tooltip = style.tooltip;
            if (tooltip == null) {
                tooltip = new Style.Tooltip();
                style.tooltip = tooltip;
            }

            RuleApp appliedRule = node.getAppliedRuleApp();
            if (appliedRule != null) {
                tooltip.addRule(appliedRule.rule().name().toString());
            }
            PosInOccurrence pio = appliedRule == null ? null : appliedRule.posInOccurrence();
            if (pio != null) {
                tooltip.addPosInOccurrence(pio);
            }

            final String notes = node.getNodeInfo().getNotes();
            if (notes != null) {
                tooltip.addNotes(notes);
            }

            Icon defaultIcon;
            if (NodeInfoVisualizer.hasInstances(node)) {
                defaultIcon = IconFactory.WINDOW_ICON.get();
            } else if (notes != null) {
                defaultIcon = IconFactory.editFile(16);
            } else if (node.getNodeInfo().isUselessApplication()) {
                defaultIcon = IconFactory.uselessAppLogo(16);
            } else if (node.getNodeInfo().getInteractiveRuleApplication()) {
                defaultIcon = IconFactory.interactiveAppLogo(16);
            } else if (node.getNodeInfo().getScriptRuleApplication()) {
                defaultIcon = IconFactory.scriptAppLogo(16);
            } else {
                defaultIcon = null;
            }

            boolean isBranch = false;
            List<Node> child = treeNode.findChild(node);
            if (!(treeNode instanceof GUIOneStepChildTreeNode) && child.size() == 1
                    && child.get(0).getNodeInfo().getBranchLabel() != null) {
                isBranch = true;
                style.setText(style.text() + ": " + child.get(0).getNodeInfo().getBranchLabel());
            }
            if (isBranch && node.childrenCount() > 1) {
                defaultIcon = getOpenIcon();
                tooltip.setTitle("A branch node with all children hidden");
            }
            style.icon = defaultIcon;

            var text = style.text();
            // Elide text and move it to additional info
            // This does not influence the search since it does not use the text
            if (text.length() > 60 && treeNode instanceof GUIProofTreeNode) {
                style.setText(text.substring(0, 60) + "...");
                // This should only happen if node.name() uses the active statement
                // Pretty print it to make it readable
                if (appliedRule != null) {
                    tooltip.setTitle(appliedRule.rule().name().toString());
                }
                var active = node.getNodeInfo().getActiveStatement();
                String info = null;
                if (active != null) {
                    PrettyPrinter printer = PrettyPrinter.purePrinter();
                    printer.print(active);
                    info = printer.result();
                }
                info = info == null ? node.name() : cutAfterNLines(info, 5);
                tooltip.addAdditionalInfo("Active statement",
                    LogicPrinter.escapeHTML(info, true), true);
            }
        }

        private void checkNotes(Style style, GUIAbstractTreeNode treeNode) {
            Node node = treeNode.getNode();
            if (node == null) {
                return;
            }
            // This seems to do nothing at all even though the background color gets set correctly
            if (node.getNodeInfo().getNotes() != null) {
                style.background = ORANGE_COLOR.get();
            } else {
                if (node.getNodeInfo().getActiveStatement() != null) {
                    style.background = LIGHT_BLUE_COLOR.get();
                } else {
                    // style.background = Color.white;
                }
            }
        }

        private void renderOneStepSimplification(Style style, GUIOneStepChildTreeNode node) {
            style.foreground = GRAY_COLOR.get();
            style.icon = IconFactory.oneStepSimplifier(16);
            RuleApp app = node.getRuleApp();
            if (app == null) {
                return;
            }
            style.setText(app.rule().name().toString());
            Style.Tooltip tooltip = style.tooltip;
            if (tooltip == null) {
                tooltip = new Style.Tooltip();
                style.tooltip = tooltip;
            }
            tooltip.addRule(style.text());
            PosInOccurrence pio = app.posInOccurrence();
            if (pio != null) {
                tooltip.addPosInOccurrence(pio);
            }
        }

        @Override
        public Component getTreeCellRendererComponent(JTree tree, @Nullable Object value,
                boolean sel, boolean expanded, boolean leaf, int row, boolean hasFocus) {
            if (proof == null || proof.isDisposed()
                    || !(value instanceof GUIAbstractTreeNode node)) {
                // print dummy tree
                return super.getTreeCellRendererComponent(tree, value, sel, expanded, leaf, row,
                    hasFocus);
            }

            super.getTreeCellRendererComponent(tree, value, sel, expanded, leaf, row, hasFocus);

            Style style = initStyleForNode(node);

            Color foreground = style.foreground;
            setForeground(foreground == null ? (Color) null : foreground);
            Color background = style.background;
            setBackground(background == null ? (Color) null : background);

            if (style.border != null) {
                setBorder(BorderFactory.createLineBorder(style.border));
            } else {
                // set default
                setBorder(null);
            }

            Font currentFont = getFont();
            if (currentFont != null) {
                setFont(currentFont.deriveFont(Font.PLAIN));
            }
            // For performance reasons, we render the tooltips now lazily ...
            // String tooltip = renderTooltip(style.tooltip);
            // setToolTipText(tooltip);
            setText(style.text());
            setIconNullSafe(style.icon);

            return this;
        }

        /**
         * Swing's {@link JLabel#setIcon} accepts a {@code null} icon (it simply clears the icon),
         * but its parameter is annotated non-null by the checker; a missing icon is a legitimate
         * rendering state (plain text nodes), suppressed with a scoped key.
         */
        @SuppressWarnings("argument.type.incompatible")
        private void setIconNullSafe(@Nullable Icon icon) {
            setIcon(icon);
        }

        /**
         * Creates a new Style object and fills it for the given node.
         *
         * @param node the tree node
         * @return the created Style with all the info about the node
         */
        public Style initStyleForNode(GUIAbstractTreeNode node) {
            Style style = new Style();
            style.foreground = UIManager.getColor("Label.foreground");
            style.background = UIManager.getColor("Label.background");
            // Normalize whitespace
            style.setText(node.toString().replaceAll("\\s+", " "));
            style.border = null;
            style.tooltip = new Style.Tooltip();
            style.icon = null;

            for (Styler<GUIAbstractTreeNode> it : stylers) {
                it.style(style, node);
            }
            return style;
        }
    }

    public @Nullable Node getSelectedNode() {
        TreePath sp = delegateView.getSelectionPath();
        if (sp == null) {
            return null;
        }
        Object treeNode = sp.getLastPathComponent();
        return (treeNode instanceof GUIAbstractTreeNode)
                ? ((GUIAbstractTreeNode) treeNode).getNode()
                : null;
    }

    /**
     * Record used to store the state of the proof tree view for a particular proof such that it can
     * be stored and
     * restored when switching proofs
     *
     * @param model the {@link GUIProofTreeModel} of the proof
     * @param expansionState the expanded tree paths
     * @param selectionPath the path to the currently selected node, or {@code null} if none was
     *        selected
     * @param scrollState the state of the scroll pane
     */
    record ProofTreeViewState(GUIProofTreeModel model,
            Collection<TreePath> expansionState,
            @Nullable TreePath selectionPath,
            Integer scrollState) {
    }
}
