/** Hoisting the local class must preserve the argument of its explicit constructor. */
public class LocalConstructor {
    /*@ public normal_behavior
      @ ensures \result == 42;
      @ also
      @ public normal_behavior
      @ ensures \result == 0;
      @*/
    public int read() {
        class C {
            int x;

            C(int v) {
                x = v;
            }
        }
        return new C(42).x;
    }
}
