package q;

/**
 * The access occurs in a class nested in the subclass. The receiver has the class that declares
 * the protected field, which is no subclass of the accessing subclass (JLS 6.6.2.1).
 */
public class T extends p.A {
    public final class In {
        /*@ public normal_behavior
          @ ensures \result == a.f;
          @*/
        public int m(p.A a) {
            return 0;
        }
    }
}
