/** C extends the inner class D5A.B. The name sm denotes D5.sm: D5A.B has no member sm, so the enclosing class D5 is searched. */
public class D5 {
    static int sm() { return 2; }
    public final class C extends D5A.B {
        public C(D5A a) { a.super(); }
        int call() { return sm(); }
    }
    public static int run() { D5 t = new D5(); C c = t.new C(new D5A()); return c.call(); }
}
class D5A { static int sm() { return 1; } public class B { } }
