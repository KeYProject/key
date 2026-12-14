/**
 * This example specifies and verifies the permutation property of a sorting
 * algorithm using multiset comprehensions.
 * Sortedness is intentionally not specified here.
 * The source code is the same as quicksort/QuickSort.java, but the permutation
 * specification can be proven automatically, without proof scripts.
 *
 * @author Silvia Zoraqi, Lukas Grätz, 2025
 *
 * based on:
 * @author Mattias Ulbrich, 2015
 */

class Quicksort {

    /*@ public normal_behaviour
      @  ensures (\msetRange int k; 0; array.length-1; array[k]) == \old((\msetRange int k; 0; array.length-1; array[k]));
      @  assignable array[*];
      @*/
    public void sort(int[] array) {
        if(array.length > 0) {
            sort(array, 0, array.length-1);
        }
    }

    /*@ public normal_behaviour
      @  requires 0 <= from;
      @  requires to < array.length;
      @  ensures (\msetRange int k; 0; array.length-1; array[k]) == \old((\msetRange int k; 0; array.length-1; array[k]));
      @  assignable array[*];
      @  measured_by to - from + 1;
      @*/
    private void sort(int[] array, int from, int to) {
        if(from < to) {
            int splitPoint = split(array, from, to);
            sort(array, from, splitPoint-1);
            sort(array, splitPoint+1, to);
        }
    }

    /*@ public normal_behaviour
      @  requires 0 <= from && from < to && to <= array.length-1;
      @  ensures (\msetRange int k; 0; array.length-1; array[k]) == \old((\msetRange int k; 0; array.length-1; array[k]));
      @  ensures from <= \result && \result <= to;
      @  assignable array[*];
      @*/
    private int split(int[] array, int from, int to) {

        int i = from;
        int pivot = array[to];

        /*@
          @ loop_invariant from <= i && i <= j;
          @ loop_invariant from <= j && j <= to;
          @ loop_invariant (\msetRange int k; 0; array.length-1; array[k]) == \old((\msetRange int k; 0; array.length-1; array[k]));
          @ decreases to + to - j - i + 2;
          @ assignable array[*];
          @*/
        for(int j = from; j < to; j++) {
            if(array[j] <= pivot) {
                int t = array[i];
                array[i] = array[j];
                array[j] = t;
                i++;
            }
        }

        // FIXME: this assignment has no effect, it should be a loop invariant
        pivot = array[to];

        array[to] = array[i];
        array[i] = pivot;

        return i;

    }
}
