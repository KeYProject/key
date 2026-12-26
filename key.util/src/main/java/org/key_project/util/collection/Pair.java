/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.util.collection;

import java.util.Collection;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import org.jspecify.annotations.Nullable;

/**
 * Simple value object to hold two values.
 *
 * @param <T1> type of first element
 * @param <T2> type of second element
 */
public class Pair<T1 extends @Nullable Object, T2 extends @Nullable Object> {
    /**
     * First element.
     */
    public final T1 first;
    /**
     * Second element.
     */
    public final T2 second;


    /**
     * Construct a new pair containing the given values.
     *
     * @param first first element
     * @param second second element
     */
    public Pair(T1 first, T2 second) {
        this.first = first;
        this.second = second;
    }


    public String toString() {
        return "(" + first + ", " + second + ")";
    }


    @Override
    public boolean equals(@Nullable Object o) {
        if (!(o instanceof Pair<?, ?> p)) {
            return false;
        }
        return Objects.equals(first, p.first) && Objects.equals(second, p.second);
    }


    @Override
    public int hashCode() {
        // Same value as Objects.hash(first, second) but without allocating the varargs Object[]
        // on every call (Pair is heavily used as a hash-map key during proof search).
        int result = 31 + (first == null ? 0 : first.hashCode());
        return 31 * result + (second == null ? 0 : second.hashCode());
    }

    // ----------------------------------------------------------------
    // convenience methods to operate on collections of pairs

    /**
     * Convert a collection of pairs into a map.
     *
     * @throws IllegalArgumentException if it contains duplicate first entries
     */
    @SuppressWarnings("argument.type.incompatible") // JDK collections accept null keys/elements

    public static <S extends @Nullable Object, T extends @Nullable Object> Map<S, T> toMap(
            Collection<Pair<S, T>> pairs) {
        Map<S, T> res = new java.util.LinkedHashMap<>();
        for (Pair<S, T> p : pairs) {
            if (res.containsKey(p.first)) {
                throw new IllegalArgumentException(
                    "Cannot covert " + pairs + " into a map; it contains duplicate first entries.");
            }
            res.put(p.first, p.second);
        }
        return res;
    }

    /**
     * Returns the set of first entries from a collection of pairs.
     */
    @SuppressWarnings("argument.type.incompatible") // JDK collections accept null keys/elements

    public static <S extends @Nullable Object, T extends @Nullable Object> Set<S> getFirstSet(
            Collection<Pair<S, T>> pairs) {
        Set<S> res = new java.util.HashSet<>();
        for (Pair<S, T> p : pairs) {
            res.add(p.first);
        }
        return res;
    }

    /**
     * Returns the set of second entries from a collection of pairs.
     */
    @SuppressWarnings("argument.type.incompatible") // JDK collections accept null keys/elements

    public static <S extends @Nullable Object, T extends @Nullable Object> Set<T> getSecondSet(
            Collection<Pair<S, T>> pairs) {
        Set<T> res = new java.util.HashSet<>();
        for (Pair<S, T> p : pairs) {
            res.add(p.second);
        }
        return res;
    }
}
