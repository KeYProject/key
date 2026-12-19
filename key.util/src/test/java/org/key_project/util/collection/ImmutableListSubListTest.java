/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.util.collection;

import java.util.List;
import java.util.stream.IntStream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 *
 * @author Alexander Weigl
 * @version 1 (16.05.26)
 */
class ImmutableListSubListTest {
    private final ImmutableList<Integer> seq =
        new ImmutableListArray<>(ImmutableListArrayTest.create(5));
    private final ImmutableListConcat<Integer> data = new ImmutableListConcat<>(
        seq,
        new ImmutableListList<>(ImmutableListListTest.createList(5)));
    private final ImmutableListConcat<Integer> listEmpty = new ImmutableListConcat<>(
        new ImmutableListArray<>(new Integer[0]), new ImmutableListList<>(List.of()));

    @Test
    void test() {
        assertThat(data.take(1)).containsExactly(1);
        assertThat(data.take(0)).isEqualTo(listEmpty);

        assertThat(data.take(5))
                .hasSize(5)
                .containsExactly(1, 2, 3, 4, 5)
                .isEqualTo(seq);

        assertThat(data.skip(5))
                .hasSize(5)
                .containsExactly(1, 2, 3, 4, 5)
                .isEqualTo(seq);
    }

    @Test
    void viewOfView() {
        final ImmutableList<Integer> view = data.skip(2).take(6).skip(1);
        assertThat(view).hasSize(5).containsExactly(4, 5, 1, 2, 3);
        assertThat(view.reverse().tail()).containsExactly(2, 1, 5, 4);
        assertThat(view.skip(5)).isEmpty();

        assertThrows(IndexOutOfBoundsException.class, () -> view.get(-1));
        assertThrows(IndexOutOfBoundsException.class, () -> view.take(2).get(-1));
        assertThrows(IndexOutOfBoundsException.class, () -> view.get(5));
        assertThrows(IllegalArgumentException.class, () -> view.skip(6));
        assertThrows(IllegalArgumentException.class, () -> view.take(6));
    }

    @Test
    @Timeout(20)
    void longListIsTraversedWithHeadAndTail() {
        final int size = 100_000;
        ImmutableList<Integer> list =
            ImmutableList.fromList(IntStream.range(0, size).boxed().toList());
        for (int i = 0; i < size; i++) {
            assertEquals(i, list.head());
            list = list.tail();
        }
        assertTrue(list.isEmpty());
    }
}
