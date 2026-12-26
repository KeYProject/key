/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.prooftree;

import javax.swing.tree.TreeNode;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.proof.Node;

import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;

/**
 * A special kind of gui proof tree node to show intermediate steps of the
 * {@link de.uka.ilkd.key.rule.OneStepSimplifier}.
 *
 * These nodes are leaves.
 */
@NullMarked
public class GUIOneStepChildTreeNode extends GUIAbstractTreeNode {

    private final RuleApp app;
    private final int formulaNr;
    private final GUIAbstractTreeNode parent;

    public GUIOneStepChildTreeNode(GUIProofTreeModel tree, GUIAbstractTreeNode parent,
            RuleApp app, int formulaNr) {
        super(tree, parent.getNode());
        this.parent = parent;
        this.app = app;
        this.formulaNr = formulaNr;
    }

    @Override
    public TreeNode getChildAt(int childIndex) {
        return null;
    }

    @Override
    public int getChildCount() {
        return 0;
    }

    @Override
    public TreeNode getParent() {
        return parent;
    }

    @Override
    public boolean isLeaf() {
        return true;
    }

    /**
     * The node's label without the applied on information.
     * The term is shown in the tooltip and can still be
     * searched through {@link #getSearchString()}.
     */
    @Override
    public String toString() {
        return app.rule().name().toString();
    }

    public RuleApp getRuleApp() {
        return app;
    }

    public int getFormulaNr() {
        return formulaNr;
    }

    @Override
    public void flushCache() {
        // nothing to do
    }

    @Override
    public @NonNull String getSearchString() {
        Services services = parent.getNode().proof().getServices();
        String prettySubTerm =
            LogicPrinter.quickPrintTerm((JTerm) app.posInOccurrence().subTerm(), services);
        return app.rule().name() + " ON " + prettySubTerm;
    }
}
