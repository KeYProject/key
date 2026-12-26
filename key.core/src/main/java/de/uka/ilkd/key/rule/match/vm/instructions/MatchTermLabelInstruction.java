/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.match.vm.instructions;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.TermLabel;
import de.uka.ilkd.key.logic.op.TermLabelSV;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.LogicServices;
import org.key_project.logic.SyntaxElement;
import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.prover.rules.matcher.vm.instruction.MatchInstruction;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Matches the term labels of a labelled pattern term, in place (the cursor does not move; the
 * current element is the labelled term itself). Only label <em>schema variables</em> in the
 * pattern participate: each one is instantiated with the source term's whole label set (or, if
 * already instantiated, all of its labels must occur on the source term); concrete pattern labels
 * are ignored. See the in-code TODO for the intended refinement of these semantics.
 */
@NullMarked
public class MatchTermLabelInstruction implements MatchInstruction {

    private final ImmutableListArray<TermLabel> labels;

    public MatchTermLabelInstruction(ImmutableList<TermLabel> labels) {
        this.labels = ImmutableList.asArray(labels);
    }

    private @Nullable MatchResultInfo match(TermLabelSV sv, JTerm instantiationCandidate,
            MatchResultInfo matchCond, LogicServices services) {

        final SVInstantiations svInsts = (SVInstantiations) matchCond.getInstantiations();
        final ImmutableList<TermLabel> inst = svInsts.getInstantiation(sv);

        if (inst == null) {
            return matchCond.setInstantiations(
                svInsts.add(sv, instantiationCandidate.getLabels(), TermLabel.class, services));
        } else {
            for (TermLabel o : inst) {
                if (!instantiationCandidate.containsLabel(o)) {
                    return null;
                }
            }
            return matchCond;
        }
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public @Nullable MatchResultInfo match(SyntaxElement actualElement,
            MatchResultInfo matchConditions, LogicServices services) {
        final JTerm term = (JTerm) actualElement;
        MatchResultInfo result = matchConditions;
        // TODO: Define a sane version of taclet matching for term labels
        // at the moment any termlabbel SV matches on all labels (or no label) (i.e., t<l1,l2> will
        // match l1 and l2 against all labels and both will have
        // all labels of the concret term as instantiation)
        for (int i = 0; i < labels.size() && result != null; i++) {
            final TermLabel templateLabel = labels.get(i);
            // ignore all labels which are not schema variables
            // if intended to match concrete label, match against schema label
            // and use an appropriate variable condition
            if (templateLabel instanceof TermLabelSV labelSV) {
                result = match(labelSV, term, result, services);
            }
        }
        return result;
    }

}
