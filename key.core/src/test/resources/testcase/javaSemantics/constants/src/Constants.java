/**
 * Static final fields whose initializers are constant expressions (JLS 15.29) and static final fields
 * whose initializers are not.
 */
public class Constants implements Limits {
    static final int SECOND_A = 1, SECOND_B = 2;
    static final int CAST = (byte) 300;
    static final int CONDITIONAL = false ? 1 : 2;
    static final long PRODUCT = 2000000000 * 2L;
    static final boolean GREATER = CAST > CONDITIONAL;
    static final char NEWLINE = '\n';
    static final String NAME = "ab";

    static final int[] ARRAY = new int[4];
    static final Object OBJECT = new Constants();
    static final int CALL = increment(3);

    static int increment(int i) {
        return i + 1;
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean values() {
        return Constants.SECOND_B == 2 && CAST == 44 && CONDITIONAL == 2 && PRODUCT == 4000000000L
                && GREATER && NEWLINE == 10 && NAME == "ab" && "a" + "b" == NAME;
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean escapes() {
        char c = '\n';
        return c == 10 && "a\nb" != "a\\nb";
    }

    /*@ public normal_behavior
      @ ensures !\result;
      @*/
    public static boolean escapesWrong() {
        char c = '\n';
        return c == 10 && "a\nb" != "a\\nb";
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean references() {
        int[] a = ARRAY;
        Object o = OBJECT;
        return a == ARRAY && o == OBJECT;
    }

    /*@ public normal_behavior
      @ ensures !\result;
      @*/
    public static boolean referencesWrong() {
        int[] a = ARRAY;
        Object o = OBJECT;
        return a == ARRAY && o == OBJECT;
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public static int callWrong() {
        return CALL;
    }

    static class Nested {
        static int[] bounds() {
            return BOUNDS;
        }
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean interfaceField() {
        int[] b = Nested.bounds();
        return b == Limits.BOUNDS;
    }
}
