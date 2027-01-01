/** The receiver of a bound method reference may be a qualified name, e.g. {@code h.inner}. */
public final class QualifiedReceiver {
    interface Getter {
        int get();
    }

    static final class Inner {
        int v;

        int value() {
            return v;
        }
    }

    static final class Holder {
        Inner inner;
    }

    /** The receiver is read when the reference is created, not when it is invoked. */
    /*@ public normal_behavior
      @ ensures \result == 3;
      @ also
      @ public normal_behavior
      @ ensures \result == 0;
      @*/
    public int read() {
        Holder h = new Holder();
        h.inner = new Inner();
        h.inner.v = 3;
        Getter getter = h.inner::value;
        h.inner = new Inner();
        return getter.get();
    }
}
