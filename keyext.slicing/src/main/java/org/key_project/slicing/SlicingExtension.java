/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.slicing;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import javax.swing.*;

import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.core.KeYSelectionEvent;
import de.uka.ilkd.key.core.KeYSelectionListener;
import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.extension.api.ContextMenuAdapter;
import de.uka.ilkd.key.gui.extension.api.ContextMenuKind;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension;
import de.uka.ilkd.key.gui.extension.api.TabPanel;
import de.uka.ilkd.key.gui.help.HelpInfo;
import de.uka.ilkd.key.gui.settings.SettingsProvider;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.event.ProofDisposedEvent;
import de.uka.ilkd.key.proof.event.ProofDisposedListener;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.ProofIndependentSettings;

import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.slicing.graph.GraphNode;
import org.key_project.slicing.ui.ShowCreatedByAction;
import org.key_project.slicing.ui.ShowGraphAction;
import org.key_project.slicing.ui.SlicingLeftPanel;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Proof slicing extension.
 * For more details see <a href="https://keyproject.github.io/key-docs/user/ProofSlicing/">the user
 * guide</a>.
 *
 * @author Arne Keller
 */
@KeYGuiExtension.Info(name = "Slicing",
    description = "Author: Arne Keller <arne.keller@posteo.de>",
    experimental = false,
    optional = true,
    priority = 9001)
@HelpInfo(path = "/user/ProofSlicing/")
@NullMarked
public class SlicingExtension implements KeYGuiExtension,
        KeYGuiExtension.ContextMenu,
        KeYGuiExtension.Startup,
        KeYGuiExtension.LeftPanel,
        KeYGuiExtension.Settings,
        KeYSelectionListener,
        ProofDisposedListener {
    /**
     * Collection of dependency trackers attached to proofs.
     */
    public final Map<Proof, @Nullable DependencyTracker> trackers = new IdentityHashMap<>();
    /**
     * The left panel inserted into the GUI.
     */
    private @Nullable SlicingLeftPanel leftPanel = null;
    /**
     * If set to true, the rule application de-duplication algorithm is automatically limited to
     * the "safe mode" for the next loaded proof.
     */
    private boolean enableSafeModeForNextProof = false;

    /**
     * The context menu adapter used by the extension.
     */
    private final ContextMenuAdapter adapter = new ContextMenuAdapter() {
        @Override
        public <T> List<Action> getContextActions(KeYMediator mediator, ContextMenuKind<T> kind,
                @Nullable T object) {
            if (kind != ContextMenuKind.SEQUENT_VIEW) {
                return Collections.emptyList();
            }
            PosInSequent pos = (PosInSequent) object;
            // read the mediator state once: accessor calls are not refined by the checker
            Proof selectedProof = mediator.getSelectedProof();
            if (pos == null || selectedProof == null) {
                return List.of();
            }
            DependencyTracker tracker = trackers.get(selectedProof);
            PosInOccurrence pio = pos.getPosInOccurrence();
            Node selectedNode = mediator.getSelectedNode();
            if (tracker == null || pio == null || selectedNode == null) {
                return List.of();
            }
            PosInOccurrence topLevel = pio.topLevel();
            if (topLevel == null) {
                return List.of();
            }
            Node currentNode = selectedNode;
            Proof currentProof = currentNode.proof();
            Node node = tracker.getNodeThatProduced(currentNode, topLevel);
            if (node == null) {
                return List.of();
            }
            List<Action> list = new ArrayList<>();
            list.add(new ShowCreatedByAction(MainWindow.getInstance(), node));
            GraphNode graphNode = tracker.getDependencyGraph()
                    .getGraphNode(currentProof, currentNode.getBranchLocation(), topLevel);
            if (graphNode != null) {
                list.add(new ShowGraphAction(MainWindow.getInstance(), tracker, graphNode));
                // debugging dialog:
                // list.add(new ShowNodeInfoAction(MainWindow.getInstance(), tracker, graphNode));
            }
            return list;
        }
    };

    @Override
    public <T> @NonNull List<Action> getContextActions(@NonNull KeYMediator mediator,
            @NonNull ContextMenuKind<T> kind,
            @NonNull T underlyingObject) {
        return adapter.getContextActions(mediator, kind, underlyingObject);
    }

    @Override
    public void selectedProofChanged(KeYSelectionEvent<Proof> e) {
        Proof selectedProof = e.getSource().getSelectedProof();
        if (selectedProof == null) {
            return;
        }
        createTrackerForProof(selectedProof);
    }

    @Override
    public void init(MainWindow window, KeYMediator mediator) {
        mediator.addKeYSelectionListener(this);
        mediator.registerProofLoadListener(this::createTrackerForProof);
        // Slicing is single-core only. Enabling the multi-core prover suspends every
        // DependencyTracker (a non-essential listener) for the duration of each run, so it silently
        // misses the rules that run applies. Mark all existing trackers incomplete the instant the
        // multi-core prover is switched on, so a later switch back to single-core can never slice a
        // proof from a graph with a gap in it. (New trackers are not created while the multi-core
        // prover is enabled; see createTrackerForProof.)
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().addPropertyChangeListener(
            GeneralSettings.PARALLEL_PROVER_ENABLED, evt -> {
                if (ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                        .isParallelProverEnabled()) {
                    trackers.values().forEach(t -> {
                        if (t != null) {
                            t.markIncompleteAfterParallelRun();
                        }
                    });
                }
            });
    }

    private void createTrackerForProof(Proof newProof) {
        // Proof slicing is a single-core-only feature. Its DependencyTracker is a per-rule listener
        // that the parallel prover suspends for the duration of each run; it would therefore miss
        // every rule the multi-core prover applies and end up inconsistent (walking the tree later
        // throws "found formula that was not produced by any rule"). Do not attach it while the
        // multi-core prover is enabled.
        if (ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings()
                .isParallelProverEnabled()) {
            return;
        }
        trackers.computeIfAbsent(newProof, proof -> {
            if (proof == null) {
                throw new NullPointerException("Cannot track a null proof.");
            }
            proof.addProofDisposedListener(this);
            DependencyTracker tracker = new DependencyTracker(proof);
            SlicingLeftPanel panel = leftPanel;
            if (panel != null) {
                proof.addRuleAppListener(e -> panel.ruleAppliedOnProof(proof, tracker));
                proof.addProofTreeListener(panel);
                if (enableSafeModeForNextProof) {
                    SlicingSettingsProvider.getSlicingSettings()
                            .deactivateAggressiveDeduplicate(proof);
                    enableSafeModeForNextProof = false;
                }
            }
            return tracker;
        });
    }

    @Override
    public @NonNull Collection<TabPanel> getPanels(
            @NonNull MainWindow window, @NonNull KeYMediator mediator) {
        if (leftPanel == null) {
            leftPanel = new SlicingLeftPanel(mediator, this);
            mediator.addKeYSelectionListener(leftPanel);
        }
        return Collections.singleton(leftPanel);
    }

    @Override
    public void proofDisposing(ProofDisposedEvent e) {
        trackers.put(e.getSource(), null);
        trackers.remove(e.getSource());
        if (leftPanel != null) {
            leftPanel.proofDisposed(e.getSource());
        }
    }

    @Override
    public void proofDisposed(ProofDisposedEvent e) {

    }

    @Override
    public SettingsProvider getSettings() {
        return new SlicingSettingsProvider();
    }

    /**
     * Activate the de-duplication safe mode for the next loaded proof.
     */
    public void enableSafeModeForNextProof() {
        this.enableSafeModeForNextProof = true;
    }
}
