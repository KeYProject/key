/**
 * Uses of an enclosing instance that is null. Java has no such state. The enclosing instance of
 * an object is fixed at its creation (JLS 15.9.2). A null qualifier of the creation throws a
 * NullPointerException (JLS 15.9.4). KeY stores the enclosing instance in a field, so the logic
 * has states in which it is null. In such a state a method body and a constructor body run on
 * the null enclosing instance without an exception. A contract is used only after the enclosing
 * instance is shown to be not null. The proof of a contract assumes a receiver and an enclosing
 * instance that are not null.
 */
public class EnclosingNull {

    /*@ public normal_behavior
      @ ensures \result == 0;
      @ assignable \strictly_nothing;
      @*/
    final /*@ helper @*/ int zero() {
        return this == null ? 1 : 0;
    }

    public class Made {
        int v;

        /*@ public normal_behavior
          @ ensures v == 0;
          @ assignable \nothing;
          @*/
        public Made() {
            v = (EnclosingNull.this == null) ? 1 : 0;
        }
    }

    public class In {
        final int callZero() {
            return zero();
        }

        final int makeV() {
            Made m = new Made();
            return m.v;
        }

        /*@ public normal_behavior
          @ ensures \result == 0;
          @*/
        public int both() {
            return callZero() + makeV();
        }
    }
}
