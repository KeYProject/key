/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.util.Optional;

import de.uka.ilkd.key.java.JavaTools;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.statement.GhostLabelStatement;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.Transformer;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.speclang.GhostLabelSpec;

import org.key_project.logic.LogicServices;
import org.key_project.logic.Name;
import org.key_project.logic.op.Modality;
import org.key_project.prover.rules.RuleAbortException;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NonNull;

/**
 * A rule for JML ghost label statements. It removes the active label and applies a parallel update
 * snapshotting the current heap and local variables into the label's snapshot variables.
 */
public final class GhostLabelRule implements BuiltInRule {
    /** The instance. */
    public static final GhostLabelRule INSTANCE = new GhostLabelRule();
    private static final Name NAME = new Name("Ghost Label");

    private GhostLabelRule() {
    }

    @Override
    public boolean isApplicable(Goal goal, PosInOccurrence occurrence) {
        if (AbstractAuxiliaryContractRule.occursNotAtTopLevelInSuccedent(occurrence)) {
            return false;
        }
        if (Transformer.inTransformer(occurrence)) {
            return false;
        }

        JTerm target = (JTerm) occurrence.subTerm();
        if (target.op() instanceof UpdateApplication) {
            target = UpdateApplication.getTarget(target);
        }
        final SourceElement activeStatement = JavaTools.getActiveStatement(target.javaBlock());
        return activeStatement instanceof GhostLabelStatement;
    }

    @Override
    public boolean isApplicableOnSubTerms() {
        return false;
    }

    @Override
    public IBuiltInRuleApp createApp(PosInOccurrence occurrence, LogicServices services) {
        return new GhostLabelBuiltInRuleApp(this, occurrence);
    }

    @Override
    public @NonNull ImmutableList<Goal> apply(Goal goal, RuleApp ruleApp)
            throws RuleAbortException {
        if (!(ruleApp instanceof GhostLabelBuiltInRuleApp)) {
            throw new IllegalArgumentException("can only apply GhostLabelBuiltInRuleApp");
        }

        final var services = goal.getOverlayServices();
        final TermBuilder tb = services.getTermBuilder();
        final PosInOccurrence occurrence = ruleApp.posInOccurrence();
        final JTerm formula = (JTerm) occurrence.subTerm();

        JTerm update = null;
        JTerm target = formula;
        if (formula.op() instanceof UpdateApplication) {
            update = UpdateApplication.getUpdate(formula);
            target = UpdateApplication.getTarget(formula);
        }

        GhostLabelStatement statement =
            Optional.ofNullable(JavaTools.getActiveStatement(target.javaBlock()))
                    .filter(GhostLabelStatement.class::isInstance)
                    .map(GhostLabelStatement.class::cast)
                    .orElseThrow(() -> new RuleAbortException("not a JML ghost label statement."));

        GhostLabelSpec spec =
            services.getSpecificationRepository().getGhostLabelSpec(statement);
        if (spec == null) {
            throw new RuleAbortException(
                "No specification for the ghost label statement found in the specification repository.");
        }

        ImmutableList<JTerm> updates = ImmutableList.nil();
        for (var entry : spec.snapshots().entrySet()) {
            JTerm snapshot = tb.var(entry.getValue());
            JTerm current = tb.var(entry.getKey());
            updates = updates.append(tb.elementary(snapshot, current));
        }
        JTerm newUpdate = tb.parallel(updates);

        JavaBlock javaBlock = JavaTools.removeActiveStatement(target.javaBlock(), services);
        JTerm term =
            tb.prog(((Modality) target.op()).kind(), javaBlock, target.sub(0), target.getLabels());
        JTerm newTerm = tb.apply(newUpdate, term);
        if (update != null) {
            newTerm = tb.apply(update, newTerm);
        }

        ImmutableList<Goal> result = goal.split(1);
        result.head().changeFormula(new SequentFormula(newTerm), occurrence);
        return result;
    }

    @Override
    public Name name() {
        return NAME;
    }

    @Override
    public String displayName() {
        return NAME.toString();
    }

    @Override
    public String toString() {
        return NAME.toString();
    }
}
