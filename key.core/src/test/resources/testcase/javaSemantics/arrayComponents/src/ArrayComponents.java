/**
 * The implicitly declared method {@code equals} of a record with array components. It compares an
 * array component with the method {@code equals} of the array, which an array type inherits from
 * {@code Object} (JLS 8.10.3, 10.7).
 */
public class ArrayComponents {

    record Data(int[] values) {
    }

    record VariableArity(int... values) {
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean sameArray() {
        int[] a = { 1 };
        return new Data(a).equals(new Data(a));
    }

    /*@ public normal_behavior
      @ ensures !\result;
      @*/
    public static boolean sameElements() {
        return new Data(new int[] { 1 }).equals(new Data(new int[] { 1 }));
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean sameElementsWrong() {
        return new Data(new int[] { 1 }).equals(new Data(new int[] { 1 }));
    }

    /*@ public normal_behavior
      @ ensures \result;
      @*/
    public static boolean variableArity() {
        int[] a = { 1 };
        return new VariableArity(a).equals(new VariableArity(a));
    }
}
