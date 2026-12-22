/**
 * Array creation expressions whose trailing dimensions have no size (JLS 15.10.1, 15.10.2).
 */
public class ArrayCreation {

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean oneSize() {
        int[][] a = new int[2][];
        return a.length == 2 && a[0] == null && a[1] == null;
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean oneSizeWrong() {
        int[][] a = new int[2][];
        return a[1] != null;
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean twoSizes() {
        int[][][] a = new int[2][3][];
        return a.length == 2 && a[0] != a[1] && a[1].length == 3 && a[1][2] == null;
    }

    /*@ public exceptional_behavior
      @ requires n < 0;
      @ signals (NegativeArraySizeException e) true;
      @ signals_only NegativeArraySizeException;
      @*/
    public static int[][] negativeSize(int n) {
        return new int[n][];
    }
}
