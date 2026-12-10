package q;

/**
 * Accesses to a protected field outside its package that JLS 6.6.2.1 permits: on a receiver of
 * the accessing subclass or of a subclass of it, in a class nested in the subclass, by the simple
 * name, and to a static field through the declaring class.
 */
public class T extends p.A {
    /*@ public normal_behavior
      @ ensures \result == s.f;
      @*/
    public int ownClass(T s) {
        return s.f;
    }

    /*@ public normal_behavior
      @ ensures \result == s.f;
      @*/
    public int subclass(Sub s) {
        return s.f;
    }

    /*@ public normal_behavior
      @ ensures \result == p.A.g;
      @*/
    public int staticField() {
        return p.A.g;
    }

    public final class In {
        /*@ public normal_behavior
          @ ensures \result == s.f;
          @*/
        public int receiver(T s) {
            return s.f;
        }

        /*@ public normal_behavior
          @ ensures \result == f;
          @*/
        public int simpleName() {
            return f;
        }
    }
}

class Sub extends T {
}
