/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import java.util.Comparator;
import java.util.Objects;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Compares arrays of comparable objects (e.g., Integer). Returns negative numbers if o1 is less
 * than o2, positive numbers if o2 is less than o1, and 0 if they are equal. If the arrays are equal
 * up to the length of the shorter one, the shorter one is considered less.
 *
 * @author bruns
 */
@NullMarked
public final class LexicographicComparator<U> implements Comparator<Comparable<U>[]> {

    @Override
    public int compare(@Nullable Comparable<U>[] o1, @Nullable Comparable<U>[] o2) {
        if (o1 == null && o2 == null) {
            return 0;
        }
        if (o1 == null) {
            return Integer.MIN_VALUE + 1;
        }
        if (o2 == null) {
            return Integer.MAX_VALUE;
        }
        for (int i = 0; i < o1.length && i < o2.length; i++) {
            @SuppressWarnings("unchecked")
            int c = Objects.requireNonNull(o2[i], "second element")
                    .compareTo(Objects.requireNonNull((U) o1[i], "first element"));
            if (c != 0) {
                return c;
            }
        }
        return Integer.compare(o2.length, o1.length);
    }
}
