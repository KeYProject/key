/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.termgenerator;

import java.util.Iterator;
import java.util.LinkedHashSet;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.UpdateApplication;

import org.key_project.logic.LogicServices;
import org.key_project.logic.Term;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.termgenerator.TermGenerator;

import org.jspecify.annotations.NullMarked;


/**
 * The heap generator returns an iterator over all terms of sort heap that
 * <ol>
 * <li>can be found in the sequent</li>
 * <li>are top level in the sense that they are not part of a larger term expression</li>
 * <li>depending on the mode: heaps just occurring in updates are included or ignored</li>
 * </ol>
 */
@NullMarked
public class HeapGenerator implements TermGenerator {

    public static final TermGenerator INSTANCE = new HeapGenerator(true);
    public static final TermGenerator INSTANCE_EXCLUDE_UPDATES = new HeapGenerator(false);

    private final boolean includeUpdates;

    private HeapGenerator(boolean includeUpdates) {
        this.includeUpdates = includeUpdates;
    }

    @Override
    public Iterator<Term> generate(RuleApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        LinkedHashSet<Term> heaps = new LinkedHashSet<>();
        Sequent seq = goal.sequent();
        for (SequentFormula sf : seq) {
            collectHeaps(sf.formula(), heaps, goal.proof().getServices());
        }
        return heaps.iterator();
    }

    private void collectHeaps(Term term, LinkedHashSet<Term> heaps, LogicServices p_services) {
        final var services = (Services) p_services;
        if (term.sort().equals(java.util.Objects
                .requireNonNull(services.getTypeConverter().getHeapLDT()).targetSort())) {
            heaps.add(term);
        } else {
            if (!includeUpdates && term.op() instanceof UpdateApplication) {
                collectHeaps(UpdateApplication.getTarget((JTerm) term), heaps,
                    services);
            } else {
                for (int i = 0; i < term.arity(); i++) {
                    collectHeaps(term.sub(i), heaps, services);
                }
            }
        }
    }

}
