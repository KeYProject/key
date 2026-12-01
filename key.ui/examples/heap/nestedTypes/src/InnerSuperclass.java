/**
 * Superclasses that are inner classes. The constructor of an inner superclass receives an
 * enclosing instance (JLS 8.8.7.1). A call super(...) without qualifier passes the innermost
 * enclosing instance of the created object whose class has the superclass as a member. A call
 * o.super(...) passes o. It evaluates o and checks it for null before the arguments.
 */
public class InnerSuperclass {
    int v;

    /**
     * An inner superclass with a field initializer and a constructor that reads a field of the
     * enclosing instance.
     */
    public class B {
        int f = 5;
        int g;
        int ov;

        public B() {
            g = 7;
            ov = v;
        }

        public B(int a) {
            g = a;
            ov = v;
        }
    }

    public class Implicit extends B {
    }

    public class Explicit extends B {
        public Explicit(int a) {
            super(a + 1);
        }
    }

    public class Delegating extends B {
        public Delegating() {
            this(4);
        }

        public Delegating(int a) {
            super(a);
        }
    }

    /**
     * An inner class of an inner class. The superclass gets the enclosing instance of D.
     */
    public class D {
        public class Deep extends B {
        }
    }

    /**
     * The field initializer reads a field that the superclass initializes.
     */
    public class Initialized extends B {
        int h = f + 1;
    }

    /**
     * A chain of inner superclasses.
     */
    public class Chained extends Implicit {
    }

    static int counter;

    static int count() {
        counter++;
        return 1;
    }

    /*@ public normal_behavior
      @ ensures \result == 573 + 10000 * 563;
      @*/
    public static int construct() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        Implicit i = o.new Implicit();
        Explicit e = o.new Explicit(5);
        return i.f * 100 + i.g * 10 + i.ov + 10000 * (e.f * 100 + e.g * 10 + e.ov);
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int constructWrong() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        Implicit i = o.new Implicit();
        Explicit e = o.new Explicit(5);
        return i.f * 100 + i.g * 10 + i.ov + 10000 * (e.f * 100 + e.g * 10 + e.ov);
    }

    /*@ public normal_behavior
      @ ensures \result == 543 + 1000 * 573;
      @*/
    public static int delegateAndNest() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        Delegating d = o.new Delegating();
        D.Deep p = o.new D().new Deep();
        return d.f * 100 + d.g * 10 + d.ov + 1000 * (p.f * 100 + p.g * 10 + p.ov);
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int delegateAndNestWrong() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        Delegating d = o.new Delegating();
        D.Deep p = o.new D().new Deep();
        return d.f * 100 + d.g * 10 + d.ov + 1000 * (p.f * 100 + p.g * 10 + p.ov);
    }

    /*@ public normal_behavior
      @ ensures \result == 6 + 10 * 3;
      @*/
    public static int initializeAndChain() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        Initialized n = o.new Initialized();
        Chained c = o.new Chained();
        return n.h + 10 * c.ov;
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int initializeAndChainWrong() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        Initialized n = o.new Initialized();
        Chained c = o.new Chained();
        return n.h + 10 * c.ov;
    }

    /*@ public normal_behavior
      @ ensures \result == 573 + 1000 * 573 + 1000000 * 573;
      @*/
    public static int qualified() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        InnerSuperclassTop t = new InnerSuperclassTop(o);
        InnerSuperclassOther.C c = new InnerSuperclassOther().new C(o);
        InnerSuperclassSub x = new InnerSuperclassSub();
        x.v = 3;
        InnerSuperclassSub.C s = x.new C();
        return t.f * 100 + t.g * 10 + t.ov + 1000 * (c.f * 100 + c.g * 10 + c.ov)
                + 1000000 * (s.f * 100 + s.g * 10 + s.ov);
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int qualifiedWrong() {
        InnerSuperclass o = new InnerSuperclass();
        o.v = 3;
        InnerSuperclassTop t = new InnerSuperclassTop(o);
        InnerSuperclassOther.C c = new InnerSuperclassOther().new C(o);
        InnerSuperclassSub x = new InnerSuperclassSub();
        x.v = 3;
        InnerSuperclassSub.C s = x.new C();
        return t.f * 100 + t.g * 10 + t.ov + 1000 * (c.f * 100 + c.g * 10 + c.ov)
                + 1000000 * (s.f * 100 + s.g * 10 + s.ov);
    }

    /*@ public normal_behavior
      @ ensures \result == 9;
      @*/
    public static int qualifiedNull() {
        counter = 0;
        try {
            InnerSuperclassCounted t = new InnerSuperclassCounted(null);
            return 1;
        } catch (NullPointerException e) {
            return counter * 10 + 9;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 19;
      @*/
    public static int qualifiedNullWrong() {
        counter = 0;
        try {
            InnerSuperclassCounted t = new InnerSuperclassCounted(null);
            return 1;
        } catch (NullPointerException e) {
            return counter * 10 + 9;
        }
    }
}

/** A top-level class that extends the inner class InnerSuperclass.B. */
class InnerSuperclassTop extends InnerSuperclass.B {
    InnerSuperclassTop(InnerSuperclass o) {
        o.super();
    }
}

/** A top-level class whose argument of o.super(...) has a side effect. */
class InnerSuperclassCounted extends InnerSuperclass.B {
    InnerSuperclassCounted(InnerSuperclass o) {
        o.super(InnerSuperclass.count());
    }
}

/** An inner class of another class that extends InnerSuperclass.B. */
class InnerSuperclassOther {
    public class C extends InnerSuperclass.B {
        public C(InnerSuperclass o) {
            o.super();
        }
    }
}

/** A subclass of the outer class. The superclass of its inner class C gets the instance of the subclass. */
class InnerSuperclassSub extends InnerSuperclass {
    public class C extends B {
    }
}
