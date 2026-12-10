/**
 * The choice of the constructor. Constructors are not inherited (JLS 8.8). A creation new C(...),
 * a call super(...) and a call this(...) choose among the accessible constructors that the class
 * itself declares.
 */
public class ConstructorLookup {

    /**
     * A static nested class with a private constructor. The constructor is accessible in the whole
     * top-level class.
     */
    static class Base {
        int g;

        private Base() {
            g = 7;
        }
    }

    static class Explicit extends Base {
        Explicit() {
            super();
        }
    }

    static class Implicit extends Base {
    }

    /**
     * An inner class. Its superclass has a constructor whose parameter type is a subclass of the
     * outer class.
     */
    public class Inner extends LookupBase {
        int g = 7;
    }

    /*@ public normal_behavior
      @ requires k != null;
      @ ensures \result == 2;
      @*/
    public static int notInherited(LookupSubKey k) {
        LookupS s = new LookupS(k);
        return s.a * 10 + s.b;
    }

    /*@ public normal_behavior
      @ requires k != null;
      @ ensures \result == 10;
      @*/
    public static int notInheritedWrong(LookupSubKey k) {
        LookupS s = new LookupS(k);
        return s.a * 10 + s.b;
    }

    /*@ public normal_behavior
      @ ensures \result == 77;
      @*/
    public static int privateConstructor() {
        Explicit e = new Explicit();
        Implicit i = new Implicit();
        return e.g * 10 + i.g;
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int privateConstructorWrong() {
        Explicit e = new Explicit();
        Implicit i = new Implicit();
        return e.g * 10 + i.g;
    }

    /*@ public normal_behavior
      @ ensures \result == 7;
      @*/
    public static int superclassOfInner() {
        LookupOuterSub x = new LookupOuterSub();
        Inner c = x.new Inner();
        return c.f * 10 + c.g;
    }

    /*@ public normal_behavior
      @ ensures \result == 50;
      @*/
    public static int superclassOfInnerWrong() {
        LookupOuterSub x = new LookupOuterSub();
        Inner c = x.new Inner();
        return c.f * 10 + c.g;
    }
}

class LookupKey {
}

class LookupSubKey extends LookupKey {
}

/** The superclass declares a constructor for the more specific argument type. */
class LookupS0 {
    int a;

    LookupS0() {
    }

    LookupS0(LookupSubKey x) {
        a = 1;
    }
}

/** new LookupS(k) runs LookupS(LookupKey), the only constructor of the class. */
class LookupS extends LookupS0 {
    int b;

    LookupS(LookupKey x) {
        super();
        b = 2;
    }
}

/** new ConstructorLookup.Inner() runs LookupBase(), the constructor without parameters. */
class LookupBase {
    int f;

    LookupBase() {
    }

    LookupBase(LookupOuterSub x) {
        f = 5;
    }
}

class LookupOuterSub extends ConstructorLookup {
}
