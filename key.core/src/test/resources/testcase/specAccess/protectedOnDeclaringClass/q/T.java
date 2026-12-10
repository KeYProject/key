package q;

/**
 * The receiver has the class that declares the protected field. Outside the package of that class
 * the field is accessible only on a receiver of the accessing subclass (JLS 6.6.2.1).
 */
public class T extends p.A {
    /*@ public normal_behavior
      @ ensures \result == a.f;
      @*/
    public int m(p.A a) {
        return 0;
    }
}
