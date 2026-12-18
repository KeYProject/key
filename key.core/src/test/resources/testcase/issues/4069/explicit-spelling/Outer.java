public class Outer {
    public record P(int x) {
    }

    public record R(Outer.P p) {
        /*@ public normal_behavior
          @   requires p != null;
          @   ensures p == this.p;
          @ also
          @ public exceptional_behavior
          @   requires p == null;
          @   signals_only IllegalArgumentException;
          @*/
        public R(P p) {
            if (p == null)
                throw new IllegalArgumentException("null");
            this.p = p;
        }
    }
}
