/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.termgenerator;

import java.util.ArrayDeque;
import java.util.Iterator;

import de.uka.ilkd.key.logic.op.Junctor;

import org.key_project.logic.Term;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.termgenerator.TermGenerator;

import org.jspecify.annotations.NullMarked;


/**
 * Enumerate potential subformulas of a formula that could be used for a cut (taclet cut_direct).
 * This term-generator does not descend below quantifiers, only below propositional junctors
 */
@NullMarked
public class AllowedCutPositionsGenerator implements TermGenerator {

    private AllowedCutPositionsGenerator() {}

    public final static TermGenerator INSTANCE = new AllowedCutPositionsGenerator();

    @Override
    public Iterator<Term> generate(RuleApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        return new ACPIterator(pos.sequentFormula().formula(), pos.isInAntec());
    }

    private static class ACPIterator implements Iterator<Term> {
        private final ArrayDeque<Object> termStack = new ArrayDeque<>();

        // the constructor only calls helper methods that fill its own caches; the EISOP
        // initialization check cannot model them, so the calls are suppressed
        @SuppressWarnings({ "method.invocation.invalid" })
        public ACPIterator(Term t, boolean negated) {
            push(t, negated);
        }

        private void push(Term t, boolean negated) {
            termStack.push(t);
            termStack.push(negated);
        }

        @Override
        public boolean hasNext() {
            return !termStack.isEmpty();
        }

        @Override
        public Term next() {
            final boolean negated = (Boolean) termStack.pop();
            final Term res = (Term) termStack.pop();
            final var op = res.op();

            if (op == Junctor.NOT) {
                push(res.sub(0), !negated);
            } else if (op == (negated ? Junctor.OR : Junctor.AND)) {
                push(res.sub(0), negated);
                push(res.sub(1), negated);
            } else if (negated && op == Junctor.IMP) {
                push(res.sub(0), !negated);
                push(res.sub(1), negated);
            }

            return res;
        }

        @Override
        public void remove() {
            throw new UnsupportedOperationException("Remove not supported");
        }
    }
}
