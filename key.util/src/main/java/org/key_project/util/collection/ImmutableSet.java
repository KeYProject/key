/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.util.collection;

import java.util.*;
import java.util.function.Predicate;
import java.util.stream.Collector;
import java.util.stream.Collector.Characteristics;
import java.util.stream.Stream;

import org.jspecify.annotations.Nullable;

/**
 * interface implemented by non-destructive Sets. CONVENTION: Each SetOf<T> implementation has to
 * offer a public static final variable .<called>nil()
 */
public interface ImmutableSet<T extends @Nullable Object>
        extends Iterable<T>, java.io.Serializable {

    /**
     * Returns a Collector that accumulates the input elements into a new ImmutableSet.
     *
     * @return a Collector that accumulates the input elements into a new ImmutableSet.
     */
    @SuppressWarnings("nullness") // it seems some annotations are missing on Collector.of ...
    static <T extends @Nullable Object> Collector<T, Set<T>, ImmutableSet<T>> collector() {
        return Collector.of(HashSet::new, Set::add, (set1, set2) -> {
            set1.addAll(set2);
            return set1;
        }, Immutables::createSetFrom, Characteristics.UNORDERED);
    }

    /**
     * Builds a single set with the given obj.
     */
    static <T extends @Nullable Object> ImmutableSet<T> singleton(T obj) {
        ImmutableSet<T> result = DefaultImmutableSet.nil();
        return result.add(obj);
    }

    static <T extends @Nullable Object> ImmutableSet<T> empty() {
        return DefaultImmutableSet.nil();
    }

    /// Creates an immutable set populated with the given values.
    static <T> ImmutableSet<T> from(Collection<T> values) {
        var set = ImmutableSet.<T>empty();
        return set.add(values);
    }

    static <T extends @Nullable Object> ImmutableSet<T> of() {
        return empty();
    }

    @SuppressWarnings("unchecked") // varargs array is forwarded to ImmutableList.of which copies it
    static <T extends @Nullable Object> ImmutableSet<T> of(T... elems) {
        return DefaultImmutableSet.fromImmutableList(ImmutableList.of(elems));
    }

    static <T> ImmutableSet<T> from(Iterable<T> ts) {
        ImmutableSet<T> result = DefaultImmutableSet.nil();
        for (T t : ts) {
            result = result.add(t);
        }
        return result;
    }

    /**
     * @return a {@code Set} containing the same elements as this {@code ImmutableSet}
     */
    Set<T> toSet();

    /**
     * Adds an element
     *
     * @return a set containing all elements of this one and the specified element.
     */
    ImmutableSet<T> add(T element);

    /** @return union of this set with set */
    ImmutableSet<T> union(ImmutableSet<? extends T> set);

    /** @return intersection of this set with set */
    ImmutableSet<T> intersect(ImmutableSet<? extends T> set);

    /** @return Iterator<T> of the set */
    @Override
    Iterator<T> iterator();

    /** @return Stream<T> of the set */
    Stream<T> stream();

    /**
     * return true if predicate is fullfilled for at least one element
     *
     * @param predicate the predicate
     * @return true if predicate is fullfilled for at least one element
     */
    boolean exists(Predicate<T> predicate);

    /** @return true iff obj in set */
    boolean contains(@Nullable Object obj);

    /** @return true iff this set is subset of set s */
    boolean subset(ImmutableSet<? extends @Nullable Object> s);

    /** @return int the cardinality of the set */
    int size();

    /** @return true iff the set is empty */
    boolean isEmpty();

    /** @return set without element */
    ImmutableSet<T> remove(T element);

    /**
     * @return true iff this set is subset of o and vice versa.
     */
    @Override
    boolean equals(@Nullable Object o);

    @Override
    int hashCode();

    /**
     * adds an element, barfs if the element is already present
     *
     * @param element of type <T> that has to be added to this set
     * @throws NotUniqueException if the element is already present
     */
    ImmutableSet<T> addUnique(T element) throws NotUniqueException;

    /**
     * Convert the set to a Java array
     */
    <S> S[] toArray(S[] array);

    @SuppressWarnings("NullAway") // foreach var of nullable-bounded T into T-typed parameter
    default ImmutableSet<T> add(Iterable<T> seq) {
        ImmutableSet<T> cur = this;
        for (T item : seq) {
            cur = cur.add(item);
        }
        return cur;
    }
}
