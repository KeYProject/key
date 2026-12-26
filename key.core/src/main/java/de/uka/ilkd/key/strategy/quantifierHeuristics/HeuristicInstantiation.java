/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.quantifierHeuristics;

import java.util.Collections;
import java.util.EnumMap;
import java.util.Iterator;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermServices;

import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.proof.ProofGoal;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.strategy.costbased.MutableState;
import org.key_project.prover.strategy.costbased.quantifierHeuristics.TriggerTreatment;
import org.key_project.prover.strategy.costbased.termgenerator.TermGenerator;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class HeuristicInstantiation implements TermGenerator {

    /** One generator per treatment, so the option costs no allocation per instantiation. */
    private static final Map<TriggerTreatment, TermGenerator> GENERATORS;
    static {
        final EnumMap<TriggerTreatment, TermGenerator> generators =
            new EnumMap<>(TriggerTreatment.class);
        for (final TriggerTreatment t : TriggerTreatment.values()) {
            generators.put(t, new HeuristicInstantiation(t));
        }
        GENERATORS = Collections.unmodifiableMap(generators);
    }

    /** how much the instance computation is told about the theories */
    private final TriggerTreatment treatment;

    private HeuristicInstantiation(TriggerTreatment treatment) {
        this.treatment = treatment;
    }

    /**
     * The generator for the given setting of the trigger option. The setting is fixed at
     * strategy construction, like every other strategy option; reading it per generated
     * instance would take a synchronized settings lookup in the middle of proof search.
     *
     * @param treatment how much the heuristic is told about the theories
     * @return the generator
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public static TermGenerator forOption(TriggerTreatment treatment) {
        return GENERATORS.get(treatment);
    }

    @Override
    public Iterator<Term> generate(RuleApp app, PosInOccurrence pos, ProofGoal<?> goal,
            MutableState mState) {
        assert pos != null : "Feature is only applicable to rules with find";

        final var services = (Services) goal.proof().getServices();
        final Term qf = pos.sequentFormula().formula();
        final Instantiation ia =
            Instantiation.create(qf, goal.sequent(), services, treatment);
        final QuantifiableVariable var = qf.varsBoundHere(0).last();
        assert var != null;
        return new HIIterator(ia.getSubstitution().iterator(), var, services);
    }


    private static class HIIterator implements Iterator<Term> {
        private final Iterator<Term> instances;

        private final Sort quantifiedVarSort;
        private final Function quantifiedVarSortCast;

        private @Nullable Term nextInst = null;
        private final TermServices services;

        // the constructor only calls helper methods that fill its own caches; the EISOP
        // initialization check cannot model them, so the calls are suppressed
        @SuppressWarnings({ "method.invocation.invalid" })
        private HIIterator(Iterator<Term> it, QuantifiableVariable var, Services services) {
            this.instances = it;
            this.services = services;
            quantifiedVarSort = var.sort();
            quantifiedVarSortCast =
                services.getJavaDLTheory().getCastSymbol(quantifiedVarSort, services);
            findNextInst();
        }

        private void findNextInst() {
            var candidate = nextInst;
            while (candidate == null && instances.hasNext()) {
                candidate = instances.next();
                if (!candidate.sort().extendsTrans(quantifiedVarSort)) {
                    if (!quantifiedVarSort.extendsTrans(candidate.sort())) {
                        candidate = null;
                        continue;
                    }
                    candidate = services.getTermBuilder().func(quantifiedVarSortCast,
                        (JTerm) candidate);
                }
            }
            nextInst = candidate;
        }

        @Override
        public boolean hasNext() {
            return nextInst != null;
        }

        @Override
        public Term next() {
            // hasNext() is the protocol witness that nextInst is non-null.
            final Term res = Objects.requireNonNull(nextInst);
            nextInst = null;
            findNextInst();
            return res;
        }

        @Override
        public void remove() {
            throw new UnsupportedOperationException();
        }
    }

}
