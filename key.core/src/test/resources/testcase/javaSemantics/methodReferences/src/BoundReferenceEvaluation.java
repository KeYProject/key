/** A bound method reference evaluates its receiver exactly once when the reference is created. */
public class BoundReferenceEvaluation {
    interface Getter {
        int get();
    }

    static int calls;

    static String next() {
        calls = calls + 1;
        return "abc";
    }

    /*@ public normal_behavior
      @   ensures \result == 1;
      @ also
      @ public normal_behavior
      @   ensures \result == 0;
      @*/
    public static int evaluatedOnce() {
        calls = 0;
        Getter getter = next()::length;
        return calls;
    }
}
