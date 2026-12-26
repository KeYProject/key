/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.pp;

import java.lang.reflect.Array;
import java.lang.reflect.Field;
import java.lang.reflect.Modifier;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.visitor.JavaASTWalker;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.op.ModalOperatorSV;
import de.uka.ilkd.key.logic.op.ParametricFunctionInstance;
import de.uka.ilkd.key.logic.sort.GenericSort;
import de.uka.ilkd.key.logic.sort.ParametricSortInstance;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.TacletSchemaVariableCollector;
import de.uka.ilkd.key.rule.UninstantiatedGenericSortCollector;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.metaconstruct.ProgramTransformer;

import org.key_project.logic.Term;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.Trigger;
import org.key_project.prover.rules.VariableCondition;
import org.key_project.prover.rules.conditions.NewDependingOn;
import org.key_project.prover.rules.conditions.NotFreeIn;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Collects the declarations needed to print a taclet in parseable KeY rule syntax.
 *
 * <p>
 * This collector is deliberately separate from {@link Taclet#collectSchemaVars()} and
 * {@link UninstantiatedGenericSortCollector}: those methods influence matching, scripting and SMT
 * translation, while printing needs a more complete view (program blocks, varconds, triggers and
 * variable conditions). Keeping the printing-specific logic here avoids changing the behaviour of
 * existing consumers.
 * </p>
 */
@NullMarked
public final class TacletDeclarationCollector {

    private TacletDeclarationCollector() {
    }

    /**
     * Collects all schema variables that must be declared when printing the given taclet.
     *
     * @param taclet the taclet to inspect
     * @return the schema variables occurring in the taclet, including varconds, triggers and
     *         variable conditions
     */
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    public static Set<SchemaVariable> collectSchemaVars(Taclet taclet) {
        Set<SchemaVariable> result = new LinkedHashSet<>();

        TacletSchemaVariableCollector collector = new PrintingSchemaVariableCollector();
        collector.visit(taclet, true);
        for (SchemaVariable sv : collector.vars()) {
            result.add(sv);
        }

        for (var nvc : taclet.varsNew()) {
            result.add(nvc.getSchemaVariable());
        }
        for (NotFreeIn pair : taclet.varsNotFreeIn()) {
            result.add(pair.first());
            result.add(pair.second());
        }
        for (NewDependingOn pair : taclet.varsNewDependingOn()) {
            result.add(pair.first());
            result.add(pair.second());
        }

        final Trigger trigger = taclet.getTrigger();
        if (trigger != null) {
            result.add(trigger.triggerVar());
            ((JTerm) trigger.trigger()).execPostOrder(collector);
            for (var cond : trigger.avoidConditions()) {
                ((JTerm) cond).execPostOrder(collector);
            }
            for (SchemaVariable sv : collector.vars()) {
                result.add(sv);
            }
        }

        for (VariableCondition condition : taclet.getVariableConditions()) {
            collectSchemaVarsFromObject(condition, result);
        }
        return result;
    }

    /**
     * Schema-variable collector for printing. The production collector deliberately does not
     * descend into meta-construct arguments that are not part of the AST child list, because
     * ignoring them is required for matching. The pretty printer, however, emits these arguments,
     * so they have to be declared as well.
     */
    private static final class PrintingSchemaVariableCollector
            extends TacletSchemaVariableCollector {

        @Override
        protected ImmutableList<SchemaVariable> collectSVInProgram(JavaBlock jb,
                ImmutableList<SchemaVariable> vars) {
            ImmutableList<SchemaVariable> result = super.collectSVInProgram(jb, vars);
            MetaConstructArgumentCollector collector =
                new MetaConstructArgumentCollector(jb.program(), result);
            collector.start();
            return collector.getSchemaVariables();
        }
    }

    /**
     * Collects the schema-variable arguments of meta constructs. The meta-construct body is
     * already visited as an ordinary AST child, and loop labels are already reported by
     * {@link ProgramTransformer#neededInstantiations}, so both are skipped here.
     */
    private static final class MetaConstructArgumentCollector extends JavaASTWalker {

        private ImmutableList<SchemaVariable> result;

        private MetaConstructArgumentCollector(ProgramElement root,
                ImmutableList<SchemaVariable> vars) {
            super(root);
            result = vars;
        }

        private ImmutableList<SchemaVariable> getSchemaVariables() {
            return result;
        }

        @Override
        protected void doAction(ProgramElement node) {
            if (node instanceof ProgramTransformer transformer) {
                for (ProgramElement argument : transformer.getArguments()) {
                    if (argument instanceof SchemaVariable sv && argument != transformer.body()
                            && !result.contains(sv)) {
                        result = result.prepend(sv);
                    }
                }
            }
        }
    }

    /**
     * Collects all generic sorts that must be registered when re-parsing the printed taclet.
     *
     * @param taclet the taclet to inspect
     * @return the generic sorts occurring in the taclet, including parametric function arguments
     *         and varconds
     */
    public static Set<GenericSort> collectGenericSorts(Taclet taclet) {
        Set<GenericSort> result = new LinkedHashSet<>();
        PrintingGenericSortCollector collector =
            new PrintingGenericSortCollector(SVInstantiations.EMPTY_SVINSTANTIATIONS);
        collector.visit(taclet, true);
        result.addAll(collector.getSortList());

        for (SchemaVariable sv : collectSchemaVars(taclet)) {
            if (!(sv instanceof ModalOperatorSV)) {
                collectGenericSorts(sv.sort(), result);
            }
        }
        for (var nvc : taclet.varsNew()) {
            collectGenericSorts(nvc.getSchemaVariable().sort(), result);
            if (nvc instanceof de.uka.ilkd.key.rule.NewVarcond keyVarcond) {
                final KeYJavaType type = keyVarcond.getType();
                if (type != null) {
                    collectGenericSorts(java.util.Objects.requireNonNull(type.getSort()), result);
                }
            }
        }
        for (NotFreeIn pair : taclet.varsNotFreeIn()) {
            collectGenericSorts(pair.first().sort(), result);
            collectGenericSorts(pair.second().sort(), result);
        }
        for (NewDependingOn pair : taclet.varsNewDependingOn()) {
            collectGenericSorts(pair.first().sort(), result);
            collectGenericSorts(pair.second().sort(), result);
        }
        for (VariableCondition condition : taclet.getVariableConditions()) {
            collectGenericSortsFromObject(condition, result);
        }
        if (taclet.hasTrigger()) {
            collectGenericSortsFromObject(java.util.Objects.requireNonNull(taclet.getTrigger()),
                result);
        }
        return result;
    }

    private static void collectGenericSorts(Sort sort, Set<GenericSort> result) {
        if (sort instanceof GenericSort genericSort) {
            result.add(genericSort);
        } else if (sort instanceof ParametricSortInstance parametricSort) {
            for (var argument : parametricSort.getArgs()) {
                collectGenericSorts(argument.sort(), result);
            }
        }
    }

    private static void collectSchemaVarsFromObject(@Nullable Object object,
            Set<SchemaVariable> result) {
        collectSchemaVarsFromObject(object, result,
            Collections.newSetFromMap(new IdentityHashMap<>()));
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private static void collectSchemaVarsFromObject(@Nullable Object object,
            Set<SchemaVariable> result, Set<Object> visited) {
        if (object == null || visited.contains(object)) {
            return;
        }
        if (object instanceof SchemaVariable sv) {
            result.add(sv);
            return;
        }
        if (object instanceof String || object instanceof Number || object instanceof Boolean
                || object instanceof Enum<?> || object instanceof Sort) {
            return;
        }
        if (object instanceof Map<?, ?> map) {
            for (Object value : map.values()) {
                collectSchemaVarsFromObject(value, result, visited);
            }
            return;
        }
        if (object instanceof Iterable<?> iterable) {
            for (Object element : iterable) {
                collectSchemaVarsFromObject(element, result, visited);
            }
            return;
        }
        Class<?> clazz = object.getClass();
        if (clazz.isArray()) {
            for (int i = 0; i < Array.getLength(object); i++) {
                collectSchemaVarsFromObject(Array.get(object, i), result, visited);
            }
            return;
        }
        if (!clazz.getName().startsWith("de.uka.ilkd.key.rule")) {
            return;
        }
        visited.add(object);
        for (Field field : clazz.getDeclaredFields()) {
            if (Modifier.isStatic(field.getModifiers()) || field.getType().isPrimitive()) {
                continue;
            }
            try {
                field.setAccessible(true);
                collectSchemaVarsFromObject(field.get(object), result, visited);
            } catch (ReflectiveOperationException | RuntimeException e) {
                // best effort: an inaccessible field cannot contribute to the declarations
            }
        }
    }

    private static void collectGenericSortsFromObject(@Nullable Object object,
            Set<GenericSort> result) {
        collectGenericSortsFromObject(object, result,
            Collections.newSetFromMap(new IdentityHashMap<>()));
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private static void collectGenericSortsFromObject(@Nullable Object object,
            Set<GenericSort> result, Set<Object> visited) {
        if (object == null || visited.contains(object)) {
            return;
        }
        if (object instanceof Sort sort) {
            collectGenericSorts(sort, result);
            return;
        }
        if (object instanceof String || object instanceof Number || object instanceof Boolean
                || object instanceof Enum<?>) {
            return;
        }
        if (object instanceof Map<?, ?> map) {
            for (Object value : map.values()) {
                collectGenericSortsFromObject(value, result, visited);
            }
            return;
        }
        if (object instanceof Iterable<?> iterable) {
            for (Object element : iterable) {
                collectGenericSortsFromObject(element, result, visited);
            }
            return;
        }
        Class<?> clazz = object.getClass();
        if (clazz.isArray()) {
            for (int i = 0; i < Array.getLength(object); i++) {
                collectGenericSortsFromObject(Array.get(object, i), result, visited);
            }
            return;
        }
        if (!clazz.getName().startsWith("de.uka.ilkd.key.rule")) {
            return;
        }
        visited.add(object);
        for (Field field : clazz.getDeclaredFields()) {
            if (Modifier.isStatic(field.getModifiers()) || field.getType().isPrimitive()) {
                continue;
            }
            try {
                field.setAccessible(true);
                collectGenericSortsFromObject(field.get(object), result, visited);
            } catch (ReflectiveOperationException | RuntimeException e) {
                // best effort: inaccessible fields cannot contribute sorts
            }
        }
    }

    /**
     * Generic-sort collector for printing. It extends the existing collector without changing it
     * and additionally inspects the arguments of parametric function instances.
     */
    private static final class PrintingGenericSortCollector
            extends UninstantiatedGenericSortCollector {

        private PrintingGenericSortCollector(SVInstantiations instantiations) {
            super(instantiations);
        }

        @Override
        public void visit(Term term) {
            super.visit(term);
            if (term.op() instanceof ParametricFunctionInstance instance) {
                for (var argument : instance.getArgs()) {
                    visitPrintingSort(argument.sort());
                }
            }
        }

        private void visitPrintingSort(Sort sort) {
            if (sort instanceof GenericSort genericSort
                    && !instantiations.getGenericSortInstantiations().isInstantiated(genericSort)) {
                sortList.add(genericSort);
            } else if (sort instanceof ParametricSortInstance parametricSort) {
                for (var argument : parametricSort.getArgs()) {
                    visitPrintingSort(argument.sort());
                }
            }
        }
    }
}
