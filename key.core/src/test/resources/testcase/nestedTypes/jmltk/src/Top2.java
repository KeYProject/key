// C extends the inner class A.B. Top2 is not a subclass of A. sm() in C is Top2.sm(): C has no
// member sm (A.B has none), so the lexically enclosing class Top2 is searched (JLS 15.12.1).
public class Top2 {
    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int sm() {
        return 2;
    }

    public final class C extends A.B {
        public C(A a) {
            a.super();
        }

        /*@ public normal_behavior
          @ ensures \result == 2;
          @*/
        public int callStatic() {
            return sm();
        }

        // False: Top2.sm() returns 2.
        /*@ public normal_behavior
          @ ensures \result == 1;
          @*/
        public int callStaticWrong() {
            return sm();
        }
    }
}
