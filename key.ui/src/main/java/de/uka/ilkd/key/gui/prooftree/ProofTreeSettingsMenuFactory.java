/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.prooftree;

import java.util.function.Supplier;
import javax.swing.*;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.docking.DynamicCMenu;
import de.uka.ilkd.key.gui.fonticons.IconFactory;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofIndependentSettings;

import bibliothek.gui.dock.common.action.CAction;
import bibliothek.gui.dock.common.action.CButton;
import bibliothek.gui.dock.common.action.CCheckBox;
import bibliothek.gui.dock.common.action.CMenu;
import org.jspecify.annotations.NonNull;

import static de.uka.ilkd.key.gui.prooftree.ProofTreePopupFactory.ICON_SIZE;

/**
 * Factory for the settings menu of the {@link ProofTreeView}.
 */
public final class ProofTreeSettingsMenuFactory {
    private ProofTreeSettingsMenuFactory() {}

    /**
     * Create the settings menu for the provided view.
     *
     * @param view the view
     * @return the constructed menu
     */
    public static @NonNull CAction create(@NonNull ProofTreeView view) {
        Supplier<CMenu> supplier = () -> {
            CMenu menu = new CMenu();

            menu.add(createSearch(view));
            menu.add(createGotoNode(view));
            menu.addSeparator();

            menu.add(createExpandAll(view));
            menu.add(createExpandGoals(view));
            menu.add(createCollapseAll(view));
            menu.addSeparator();

            for (ProofTreeViewFilter filter : ProofTreeViewFilter.ALL) {
                menu.add(createFilter(view, filter));
            }
            menu.addSeparator();

            menu.add(createLinearizedModeToggle(view));
            menu.add(createExpandOSSToggle(view));
            menu.add(createTooltipToggle());
            menu.add(createTacletInfoToggle());
            return menu;
        };

        return new DynamicCMenu("Settings",
            IconFactory.properties(MainWindow.TOOLBAR_ICON_SIZE), supplier);
    }

    private static @NonNull CButton createExpandAll(@NonNull ProofTreeView view) {
        CButton button = new CButton();
        button.setText("Expand All");
        button.setIcon(IconFactory.plus(ICON_SIZE));
        button.addActionListener(e -> ProofTreeExpansionState.expandAll(view.delegateView,
            ProofTreePopupFactory.ossPathFilter(view.isExpandOSSNodes())));
        return button;
    }

    private static @NonNull CCheckBox createFilter(@NonNull ProofTreeView view,
            @NonNull ProofTreeViewFilter filter) {
        CCheckBox check = new ProofTreeSettingsCheckBox();
        check.setText(filter.name());
        check.setEnabled(view.getDelegateModel() != null);
        check.setSelected(filter.isActive());
        // add the selection listener *after* setting the initial value
        // (to avoid re-applying the filter)
        check.intern().addSelectableListener(
            (component, selected) -> check.setEnabled(view.setFilter(filter, check.isSelected())));
        return check;
    }

    private static @NonNull CButton createSearch(@NonNull ProofTreeView view) {
        CButton button = new CButton();
        button.setText("Search");
        button.setIcon(IconFactory.search2(ICON_SIZE));
        button.setAccelerator(de.uka.ilkd.key.gui.prooftree.ProofTreeView.SEARCH_KEY_STROKE);
        button.addActionListener(e -> view.showSearchPanel());
        return button;
    }

    private static CButton createGotoNode(ProofTreeView view) {
        CButton button = new CButton();
        button.setText("Go to Node...");
        button.setIcon(IconFactory.GOTO_NODE.get(IconFactory.DEFAULT_SIZE));
        button.addActionListener(e -> view.showGotoNodeDialog());
        return button;
    }

    private static CButton createCollapseAll(ProofTreeView view) {
        CButton button = new CButton();
        button.setText("Collapse All");
        button.setIcon(IconFactory.minus(ICON_SIZE));
        button.addActionListener(e -> {
            ProofTreeExpansionState.collapseAll(view.delegateView);
            view.delegateView.expandRow(0);
        });
        return button;
    }

    private static @NonNull CButton createExpandGoals(@NonNull ProofTreeView view) {
        CButton button = new CButton();
        button.setText("Expand Goals Only");
        button.setIcon(IconFactory.expandGoals(ICON_SIZE));
        button.addActionListener(e -> {
            Proof proof = view.getMediator().getSelectedProof();
            if (proof != null) {
                for (final Goal g : proof.openGoals()) {
                    view.makeNodeExpanded(g.node());
                }
                view.collapseClosedNodes();
                // do not show selected node if it is not on the path to an
                // open goal, but do expand root
                // makeNodeVisible(mediator.getSelectedNode());
                view.delegateView.expandRow(0);
            }
        });
        return button;
    }

    private static CCheckBox createLinearizedModeToggle(ProofTreeView view) {
        CCheckBox check = new CCheckBox() {
            @Override
            protected void changed() {
                final boolean selected = isSelected();
                view.setLinearizedMode(selected);
            }
        };
        check.setText("Linearize Proof Tree");
        check.setTooltip("""
                <html>
                Show the proof tree in a more linear fashion.<br>
                When a goal is split, the "main" branch is continued
                on the same indentation level.<br>
                This includes e.g. the "Normal Execution" of symbolic execution rules
                and the "TRUE" branch of cuts.
                </html>""");
        check.setSelected(view.isLinearizedMode());
        return check;
    }

    private static CCheckBox createExpandOSSToggle(ProofTreeView view) {
        CCheckBox check = new CCheckBox() {
            @Override
            protected void changed() {
                final boolean selected = isSelected();
                view.setExpandOSSNodes(selected);
            }
        };
        check.setText("Expand One Step Simplifications nodes");
        check.setSelected(view.isExpandOSSNodes());
        return check;
    }

    private static @NonNull CCheckBox createTacletInfoToggle() {
        CCheckBox check = new CCheckBox() {
            @Override
            protected void changed() {
                final boolean selected = isSelected();
                MainWindow.getInstance().setShowTacletInfo(selected);
            }
        };
        check.setText("Show taclet info (inner nodes only)");
        check.setSelected(MainWindow.getInstance().isShowTacletInfo());
        return check;
    }

    private static @NonNull CCheckBox createTooltipToggle() {
        CCheckBox check = new CCheckBox() {
            @Override
            protected void changed() {
                /*
                 * The ToogleProofTreeTooltipAction (in the View menu) is updated via
                 * PropertyChangeListener, no manual update needed!
                 */
                final boolean selected = isSelected();
                ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                        .setShowProofTreeTooltips(selected);
            }
        };
        check.setText("Show Tooltips");
        // No PropertyChangeListener needed, since the menu is always freshly generated.
        final boolean setting =
            ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings().isShowProofTreeTooltips();
        check.setSelected(setting);
        return check;
    }

    /**
     * The checkbox used in the proof tree settings.
     *
     * @author Arne Keller
     */
    private static class ProofTreeSettingsCheckBox extends CCheckBox {
        @Override
        protected void changed() {
            // intentionally empty, a listener is added in the menu factory
        }
    }

}
