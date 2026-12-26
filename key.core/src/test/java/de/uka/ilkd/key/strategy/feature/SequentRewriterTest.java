/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy.feature;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;

import org.key_project.logic.Name;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.GenerationalCache;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Tests which store, anon and create terms {@link SequentRewriter} removes from the heap of a
 * select term, and that it replaces a heap constant by its definition at most once.
 */
@Timeout(value = 30, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
@SuppressWarnings("initialization.static.field.uninitialized")
class SequentRewriterTest {
    @TempDir
    static Path dir;

    private static KeYEnvironment<?> env;
    private static Services services;
    private static TermBuilder tb;
    private static Sort intSort;
    private static Sort booleanSort;
    private static JTerm x;
    private static JTerm y;
    private static JTerm created;
    private static JTerm heap;
    private static JTerm h1;
    private static JTerm h2;
    private static JTerm anonHeap;
    private static JTerm o;
    private static JTerm p;

    @BeforeAll
    static void load() throws Exception {
        env = KeYEnvironment
                .load(Files.writeString(dir.resolve("C.java"), "final class C { int x; int y; }"));
        services = env.getServices();
        tb = services.getTermBuilder();
        final HeapLDT heapLDT =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT");
        final KeYJavaType type =
            Objects.requireNonNull(services.getJavaInfo().getKeYJavaType("C"), "type C");
        intSort = services.getTypeConverter().getIntegerLDT().targetSort();
        booleanSort = services.getTypeConverter().getBooleanLDT().targetSort();
        x = tb.func(heapLDT.getFieldSymbolForPV(
            (LocationVariable) Objects.requireNonNull(
                services.getJavaInfo().getAttribute("x", type),
                "field x"),
            services));
        y = tb.func(heapLDT.getFieldSymbolForPV(
            (LocationVariable) Objects.requireNonNull(
                services.getJavaInfo().getAttribute("y", type),
                "field y"),
            services));
        created = tb.func(heapLDT.getCreated());
        heap = tb.getBaseHeap();
        h1 = createConstant("h1", heapLDT.targetSort());
        h2 = createConstant("h2", heapLDT.targetSort());
        anonHeap = createConstant("anonHeap", heapLDT.targetSort());
        final Sort typeSort = Objects.requireNonNull(type.getSort(), "sort of C");
        o = createConstant("o", typeSort);
        p = createConstant("p", typeSort);
    }

    @AfterAll
    static void dispose() {
        env.dispose();
    }

    @Test
    void anonOfOtherFieldsIsRemovedForCreatedObject() {
        final JTerm term = tb.select(intSort, tb.anon(heap, tb.singleton(o, x), anonHeap), o, y);
        assertEquals(tb.zTerm(2), rewrite(term, createCreatedEquation(heap, o, true),
            tb.equals(tb.select(intSort, heap, o, y), tb.zTerm(2))));
    }

    @Test
    void anonIsNotRemovedForNewObject() {
        final JTerm term = tb.select(intSort, tb.anon(heap, tb.empty(), anonHeap), o, y);
        final JTerm earlier = tb.equals(tb.select(intSort, heap, o, y), tb.zTerm(1));
        assertEquals(term, rewrite(term, createCreatedEquation(heap, o, false), earlier));
        assertEquals(term, rewrite(term, earlier));
        final JTerm isCreated = tb.select(booleanSort, tb.anon(heap, tb.empty(), anonHeap), o,
            created);
        assertEquals(isCreated, rewrite(isCreated, createCreatedEquation(heap, o, false)));
    }

    @Test
    void createIsRemovedOnlyForOtherObject() {
        final JTerm term = tb.select(intSort, tb.create(heap, p), o, y);
        final JTerm earlier = tb.equals(tb.select(intSort, heap, o, y), tb.zTerm(2));
        assertEquals(tb.zTerm(2),
            rewrite(term, createCreatedEquation(heap, o, true),
                createCreatedEquation(heap, p, false), earlier));
        assertEquals(term, rewrite(term, earlier));
    }

    @Test
    void storeToOtherObjectTermIsNotRemoved() {
        final JTerm term = tb.select(intSort, tb.store(heap, p, x, tb.zTerm(1)), o, x);
        assertEquals(term,
            rewrite(term, tb.equals(tb.select(intSort, heap, o, x), tb.zTerm(2))));
    }

    @Test
    void heapIsReplacedByItsDefinition() {
        assertEquals(tb.zTerm(2), rewrite(tb.select(intSort, h1, o, y),
            tb.equals(tb.anon(heap, tb.singleton(o, x), anonHeap), h1),
            createCreatedEquation(heap, o, true),
            tb.equals(tb.select(intSort, heap, o, y), tb.zTerm(2))));
    }

    @Test
    void heapsThatDefineEachOtherAreReplacedOnce() {
        final JTerm term = tb.select(intSort, h1, o, y);
        assertEquals(term,
            rewrite(term, tb.equals(tb.store(h1, o, x, tb.zTerm(1)), h1)));
        assertEquals(term, rewrite(term, tb.equals(tb.store(h2, o, x, tb.zTerm(1)), h1),
            tb.equals(tb.store(h1, o, x, tb.zTerm(2)), h2)));
    }

    private static JTerm createConstant(String name, Sort sort) {
        return tb.func(new JFunction(new Name(name), sort));
    }

    private static JTerm createCreatedEquation(JTerm heap, JTerm object, boolean value) {
        return tb.equals(tb.select(booleanSort, heap, object, created),
            value ? tb.TRUE() : tb.FALSE());
    }

    /**
     * Rewrites the normal form of the term with {@link SequentRewriter} for a sequent whose
     * antecedent contains the given formulas. Every term may be replaced.
     */
    private static JTerm rewrite(JTerm term, JTerm... antecedent) {
        ImmutableList<SequentFormula> formulas = ImmutableList.of();
        for (JTerm formula : antecedent) {
            formulas = formulas.append(new SequentFormula(formula));
        }
        final SequentRewriter rewriter =
            new SequentRewriter(JavaDLSequentKit.createAnteSequent(formulas),
                new GenerationalCache<>(100), services);
        return rewriter.rewrite(rewriter.normalize(term), any -> true);
    }
}
