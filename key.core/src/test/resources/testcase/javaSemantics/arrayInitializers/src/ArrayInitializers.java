/**
 * Array initializers without {@code new} (JLS 10.6) in declarations of local variables and fields,
 * and the array that {@code values()} of an enum returns.
 */
public class ArrayInitializers {
    int[] field = { 5, 6 };

    enum Kind {
        A, B, C
    }

    /*@ public normal_behavior
      @ ensures \result == 6;
      @*/
    public static int local() {
        int[] a = { 5, 6 };
        return a[1];
    }

    /*@ public normal_behavior
      @ ensures \result == 5;
      @*/
    public static int localWrong() {
        int[] a = { 5, 6 };
        return a[1];
    }

    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int nested() {
        int[][] a = { { 1 }, { 2, 3 } };
        return a[1].length;
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int empty() {
        int[] a = {};
        return a.length;
    }

    /*@ public normal_behavior
      @ ensures \result == 6;
      @*/
    public static int instanceField() {
        return new ArrayInitializers().field[1];
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean enumValues() {
        return Kind.values().length == 3 && Kind.values()[1] == Kind.B;
    }

    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int enumValuesWrong() {
        return Kind.values().length;
    }
}
