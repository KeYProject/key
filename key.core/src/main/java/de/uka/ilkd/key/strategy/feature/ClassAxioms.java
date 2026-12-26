/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.VariableSV;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.OpReplacer;
import de.uka.ilkd.key.rule.FindTaclet;
import de.uka.ilkd.key.rule.NoPosTacletApp;

import org.key_project.logic.Name;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.util.GenerationalCache;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

import static de.uka.ilkd.key.strategy.feature.NotBlockedFeature.isSameTerm;

/**
 * The class axiom taclets of a proof (rule sets {@code classAxiom} and {@code partialInvAxiom}),
 * and the formulas and terms that they add for observer terms.
 */
@NullMarked
final class ClassAxioms {
    private static final RuleSet CLASS_AXIOM = new RuleSet(new Name("classAxiom"));
    private static final RuleSet PARTIAL_INV_AXIOM = new RuleSet(new Name("partialInvAxiom"));

    /**
     * The atomic formulas, recursive calls and indices in the formulas and terms that the class
     * axiom taclets add for an observer term (see {@link #getAddedTerms}), including those added
     * for calls of other observers whose class axioms call the observer.
     *
     * @param atoms the atomic formulas
     * @param recursive the calls of the observer with arguments other than those of the observer
     *        term
     * @param indices the integer arguments of terms that are neither formulas nor arithmetic terms,
     *        such as {@code i} in {@code a[i]} and {@code i + 1} in {@code sum(i + 1)} (see
     *        {@link IntegerTerms#hasIndices})
     */
    record AxiomSubterms(Set<JTerm> atoms, Set<JTerm> recursive, Set<JTerm> indices) {
    }

    /**
     * The operators in the class axioms of an observer and, transitively, of the observers that
     * occur in them.
     *
     * @param operators the operators
     * @param recursiveFields the fields of non-object type that one equation of these class axioms
     *        selects from two different objects, such as {@code size} in
     *        {@code size = next.size + 1}
     */
    record Symbols(Set<Operator> operators, Set<Operator> recursiveFields) {
    }

    private final Services services;
    private final IntegerTerms numbers;
    /** the class axiom taclets by the observer of their find term */
    private final Map<Operator, List<FindTaclet>> taclets;
    private final GenerationalCache<JTerm, List<JTerm>> terms = new GenerationalCache<>(5000);
    private final GenerationalCache<JTerm, AxiomSubterms> axiomSubterms =
        new GenerationalCache<>(5000);
    private final Map<Operator, Symbols> symbols = new ConcurrentHashMap<>();

    /** Collects the taclets of the class axioms. They are the same for all goals of a proof. */
    ClassAxioms(Goal goal) {
        services = goal.proof().getServices();
        numbers = new IntegerTerms(services);
        taclets = goal.ruleAppIndex().tacletIndex().allNoPosTacletAppsStream()
                .map(NoPosTacletApp::taclet).filter(FindTaclet.class::isInstance)
                .map(FindTaclet.class::cast)
                .filter(taclet -> taclet.getRuleSets().contains(CLASS_AXIOM)
                        || taclet.getRuleSets().contains(PARTIAL_INV_AXIOM))
                // leave out the taclets whose added formulas contain a schema variable that only
                // the assumes sequent instantiates; each of these partial invariant taclets has a
                // version without this schema variable
                .filter(taclet -> getSchematicTerms(taclet).stream()
                        .noneMatch(term -> hasSchemaVariableNotInFind(term, taclet.find())))
                .collect(Collectors.groupingBy(taclet -> taclet.find().op()));
    }

    /**
     * Returns true if the term contains a schema variable that is not an argument of the find term.
     * Variable schema variables, which stand for bound variables, are not counted.
     */
    private static boolean hasSchemaVariableNotInFind(JTerm term, JTerm find) {
        return term.op() instanceof SchemaVariable && !(term.op() instanceof VariableSV)
                && !find.subs().exists(parameter -> parameter.op() == term.op())
                || term.subs().exists(sub -> hasSchemaVariableNotInFind(sub, find));
    }

    /**
     * Returns the operator of the term. For a limited observer, the unlimited observer is returned.
     */
    static Operator getUnlimitedOperator(JTerm term, Services services) {
        return term.op() instanceof IObserverFunction observer
                ? services.getSpecificationRepository().unlimitObs(observer)
                : term.op();
    }

    /**
     * Returns true if the term is a call of the observer, or of an observer whose class axioms call
     * the observer, directly or through other observers.
     */
    boolean isRecursive(JTerm term, Operator observer) {
        final Operator op = getUnlimitedOperator(term, services);
        return op instanceof IObserverFunction && getSymbols(op).operators().contains(observer);
    }

    /**
     * Returns the formulas that the class axiom taclets add for the observer term, and the terms
     * that replace their find term.
     */
    List<JTerm> getAddedTerms(JTerm observerTerm) {
        List<JTerm> result = terms.get(observerTerm);
        if (result == null) {
            result = new ArrayList<>();
            for (FindTaclet taclet : taclets.getOrDefault(
                getUnlimitedOperator(observerTerm, services),
                List.of())) {
                addTerms(taclet, observerTerm, result);
            }
            terms.putIfAbsent(observerTerm, result);
        }
        return result;
    }

    private void addTerms(FindTaclet taclet, JTerm observerTerm, List<JTerm> result) {
        final Map<JTerm, JTerm> instantiations = new HashMap<>();
        for (int i = 0; i < observerTerm.arity(); i++) {
            final JTerm parameter = taclet.find().sub(i);
            if (!observerTerm.sub(i).sort().extendsTrans(parameter.sort())) {
                return;
            }
            instantiations.put(parameter, observerTerm.sub(i));
        }
        final OpReplacer replacer = new OpReplacer(instantiations, services.getTermFactory());
        getSchematicTerms(taclet).forEach(term -> result.add(
            Objects.requireNonNull(replacer.replace(term), "replaced schematic term")));
    }

    private static List<JTerm> getSchematicTerms(FindTaclet taclet) {
        final List<JTerm> result = new ArrayList<>();
        for (TacletGoalTemplate template : taclet.goalTemplates()) {
            template.sequent().forEach(formula -> result.add((JTerm) formula.formula()));
            if (template.replaceWithExpressionAsObject() instanceof JTerm term) {
                result.add(term);
            }
        }
        return result;
    }

    /**
     * Returns the atomic formulas, recursive calls and indices in the class axioms for the observer
     * term (see {@link AxiomSubterms}). Of the calls of other observers that differ only in object
     * arguments, only the first is unfolded: {@link NotBlockedFeature} uses only the integer
     * arguments of the recursive calls and the indices of the result.
     */
    AxiomSubterms getAxiomSubterms(JTerm observerTerm) {
        AxiomSubterms result = axiomSubterms.get(observerTerm);
        if (result == null) {
            result = new AxiomUnfolding(observerTerm, this::getKeyWithoutObjects, term -> true)
                    .collect();
            axiomSubterms.putIfAbsent(observerTerm, result);
        }
        return result;
    }

    /**
     * Returns the atomic formulas in the class axioms for the observer term, and in the class
     * axioms for the calls of other observers whose class axioms call the observer (see
     * {@link #isRecursive}) if the calls satisfy {@code isIncluded}.
     */
    Set<JTerm> collectAtoms(JTerm observerTerm, Predicate<JTerm> isIncluded) {
        return new AxiomUnfolding(observerTerm, term -> term, isIncluded).collect().atoms();
    }

    /**
     * Returns the observer and the arguments of the term, with the sort in place of each object
     * argument.
     */
    private List<Object> getKeyWithoutObjects(JTerm term) {
        final List<Object> result = new ArrayList<>();
        result.add(getUnlimitedOperator(term, services));
        for (JTerm argument : term.subs()) {
            result.add(argument.sort().extendsTrans(services.getJavaInfo().objectSort())
                    ? argument.sort()
                    : argument);
        }
        return result;
    }

    /**
     * Collects the atomic formulas, recursive calls and indices in the formulas and terms that the
     * class axiom taclets add for an observer term, and unfolds the calls of other observers whose
     * class axioms call the observer.
     */
    private final class AxiomUnfolding {
        private final JTerm observerTerm;
        private final Operator observer;
        /** maps a call to a key; of the calls with the same key, only the first is unfolded */
        private final Function<JTerm, Object> keyFunction;
        private final Predicate<JTerm> isIncluded;
        private final Set<Object> unfolded = new HashSet<>();
        private final AxiomSubterms result =
            new AxiomSubterms(new LinkedHashSet<>(), new LinkedHashSet<>(), new LinkedHashSet<>());

        AxiomUnfolding(JTerm observerTerm, Function<JTerm, Object> keyFunction,
                Predicate<JTerm> isIncluded) {
            this.observerTerm = observerTerm;
            this.keyFunction = keyFunction;
            this.isIncluded = isIncluded;
            observer = getUnlimitedOperator(observerTerm, services);
        }

        AxiomSubterms collect() {
            for (JTerm term : getAddedTerms(observerTerm)) {
                collect(term, ImmutableList.of(observer));
            }
            return result;
        }

        /**
         * Adds the atomic formulas, recursive calls and indices of the term and of its subterms
         * outside heap terms to the result. A call of another observer whose class axioms call the
         * observer is unfolded if it satisfies {@code isIncluded}, its key is new, and its observer
         * is not on the path.
         *
         * @param path the observers whose class axioms were unfolded to reach the term, the most
         *        recent first
         */
        private void collect(JTerm term, ImmutableList<Operator> path) {
            if (term.sort() == Objects
                    .requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT")
                    .targetSort()) {
                return;
            }
            final Operator op = getUnlimitedOperator(term, services);
            if (op == observer && hasOtherArguments(term, observerTerm)) {
                result.recursive().add(term);
            } else if (term.sort() == JavaDLTheory.FORMULA && ArgumentAtoms.isAtomic(term)) {
                result.atoms().add(term);
            }
            if (numbers.hasIndices(term)) {
                term.subs().stream().filter(numbers::isInteger).forEach(result.indices()::add);
            }
            if (!path.contains(op) && isRecursive(term, observer) && isIncluded.test(term)
                    && unfolded.add(keyFunction.apply(term))) {
                getAddedTerms(term).forEach(axiom -> collect(axiom, path.prepend(op)));
            }
            term.subs().forEach(sub -> collect(sub, path));
        }
    }

    private static boolean hasOtherArguments(JTerm term, JTerm observerTerm) {
        boolean result = false;
        for (int i = 0; i < term.arity(); i++) {
            result |= !isSameTerm(term.sub(i), observerTerm.sub(i));
        }
        return result;
    }

    Symbols getSymbols(Operator observer) {
        Symbols result = symbols.get(observer);
        if (result == null) {
            result = new Symbols(new HashSet<>(), new HashSet<>());
            collectSymbols(observer, result);
            symbols.putIfAbsent(observer, result);
        }
        return result;
    }

    private void collectSymbols(Operator observer, Symbols result) {
        result.operators().add(observer);
        for (FindTaclet taclet : taclets.getOrDefault(observer, List.of())) {
            getSchematicTerms(taclet).forEach(term -> collectSymbols(term, result));
        }
    }

    private void collectSymbols(JTerm term, Symbols result) {
        final Operator op = getUnlimitedOperator(term, services);
        if (result.operators().add(op) && op instanceof IObserverFunction) {
            collectSymbols(op, result);
        } else if (op == Equality.EQUALS) {
            collectRecursiveFields(term, new HashMap<>(), result.recursiveFields());
        }
        term.subs().forEach(sub -> collectSymbols(sub, result));
    }

    /**
     * Collects the fields that the equation selects from two different objects. Fields of object
     * type are left out.
     *
     * @param objects the first object for each field
     */
    private void collectRecursiveFields(JTerm term, Map<Operator, JTerm> objects,
            Set<Operator> result) {
        if (Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT")
                .isSelectOp(term.op())
                && term.sub(2).arity() == 0
                && !term.sort().extendsTrans(services.getJavaInfo().objectSort())) {
            final Operator field = term.sub(2).op();
            final JTerm object = objects.putIfAbsent(field, term.sub(1));
            if (object != null && !isSameTerm(object, term.sub(1))) {
                result.add(field);
            }
        }
        term.subs().forEach(sub -> collectRecursiveFields(sub, objects, result));
    }
}
