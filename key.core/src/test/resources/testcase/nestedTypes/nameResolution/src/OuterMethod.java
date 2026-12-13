/**
 * Methods of an enclosing class called without qualifier. The receiver is the instance of the
 * innermost class on the lexical chain of which the method is a member (JLS 15.12.1). A private
 * method is not inherited, so it is no member of a subclass (JLS 8.2).
 */
public class OuterMethod extends OuterMethodBase {
    private int secret;

    /*@ public normal_behavior
      @ ensures \result == secret;
      @ assignable \strictly_nothing;
      @*/
    private /*@ helper @*/ int getSecret() {
        return secret;
    }

    /**
     * A subclass of the enclosing class. The call getSecret() has the receiver OuterMethod.this.
     */
    public final class Sub extends OuterMethod {
        /*@ public normal_behavior
          @ ensures \result == OuterMethod.this.secret;
          @*/
        public int callPrivate() {
            return getSecret();
        }

        /*@ public normal_behavior
          @ ensures \result == ((OuterMethod) this).secret;
          @*/
        public int callPrivateWrong() {
            return getSecret();
        }
    }

    /**
     * An inner class. The call get() has the receiver OuterMethod.this, which inherits get().
     */
    public final class In {
        int call() {
            return get();
        }
    }

    /**
     * An inner class that inherits get() itself. The call get() has the receiver this.
     */
    public final class Own extends OuterMethodBase {
        int call() {
            return get();
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 4;
      @*/
    public static int inheritedByInner() {
        OuterMethod o = new OuterMethod();
        o.k = 6;
        Own w = o.new Own();
        w.k = 4;
        return w.call();
    }

    /*@ public normal_behavior
      @ ensures \result == 6;
      @*/
    public static int inheritedByInnerWrong() {
        OuterMethod o = new OuterMethod();
        o.k = 6;
        Own w = o.new Own();
        w.k = 4;
        return w.call();
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public static int privateMethod() {
        OuterMethod o = new OuterMethod();
        o.secret = 3;
        Sub s = o.new Sub();
        return s.callPrivate();
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int privateMethodWrong() {
        OuterMethod o = new OuterMethod();
        o.secret = 3;
        Sub s = o.new Sub();
        return s.callPrivate();
    }

    /*@ public normal_behavior
      @ ensures \result == 6;
      @*/
    public static int inheritedByOuter() {
        OuterMethod o = new OuterMethod();
        o.k = 6;
        In i = o.new In();
        return i.call();
    }
}

class OuterMethodBase {
    int k;

    final int get() {
        return k;
    }
}
