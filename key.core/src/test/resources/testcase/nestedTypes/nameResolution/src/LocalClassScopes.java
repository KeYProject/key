/** The two local classes named C have disjoint scopes (JLS 6.3). */
public class LocalClassScopes {
    /** Only the first declaration of C is in scope here. */
    /*@ public normal_behavior
      @ ensures \result == 1;
      @ also
      @ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int first() {
        class C {
            int value() { return 1; }
        }
        return new C().value();
    }

    /** Hoisting this C must not redirect the allocation in first(). */
    public static int second() {
        class C {
            int value() { return 2; }
        }
        return new C().value();
    }
}
