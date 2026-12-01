/**
 * Dynamic dispatch of a method of the enclosing instance called without qualifier. The static
 * type of the call is the innermost enclosing class that has the method as a member (JLS
 * 15.12.1). The enclosing instance may belong to a subclass that overrides the method.
 */
public class OuterDispatch {
    public int get() {
        return 1;
    }

    public final class In {
        int call() {
            return get();
        }

        int callQualified() {
            return OuterDispatch.this.get();
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 33;
      @*/
    public static int overriddenInSubclass() {
        OuterDispatch o = new OuterDispatchSub();
        In i = o.new In();
        return i.call() * 10 + i.callQualified();
    }

    /*@ public normal_behavior
      @ ensures \result == 13;
      @*/
    public static int overriddenInSubclassWrong() {
        OuterDispatch o = new OuterDispatchSub();
        In i = o.new In();
        return i.call() * 10 + i.callQualified();
    }
}

class OuterDispatchSub extends OuterDispatch {
    public int get() {
        return 3;
    }
}
