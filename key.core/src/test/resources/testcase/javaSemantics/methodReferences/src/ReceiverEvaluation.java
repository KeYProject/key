/** A bound method reference evaluates its receiver once, at creation (JLS 15.13.3). */
public final class ReceiverEvaluation {
    interface Getter {
        int get();
    }

    public int calls;

    private ReceiverEvaluation next() {
        calls++;
        return this;
    }

    private int value() {
        return calls;
    }

    /** Return the count at creation and leave the final count in calls. */
    /*@ public normal_behavior
      @ ensures \result == 1 && calls == 1;
      @ also
      @ public normal_behavior
      @ ensures \result == 0 && calls == 2;
      @*/
    public int twice() {
        calls = 0;
        Getter getter = next()::value;
        int atCreation = calls;
        getter.get();
        getter.get();
        return atCreation;
    }
}
