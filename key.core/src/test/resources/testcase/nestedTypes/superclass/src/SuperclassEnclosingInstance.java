/**
 * Constructor contracts of subclasses of an inner class. The proof obligation of a constructor
 * and the contract rule state the enclosing instances that the constructor stores, including the
 * one of the superclass part of the created object.
 */
public class SuperclassEnclosingInstance {
    int v;

    /**
     * The inner superclass. Its method reads a field of its enclosing instance.
     */
    public class B {
        /*@ public normal_behavior
          @ ensures \result == SuperclassEnclosingInstance.this.v;
          @ assignable \strictly_nothing;
          @*/
        public int outer() {
            return SuperclassEnclosingInstance.this.v;
        }
    }

    public class Implicit extends B {
        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        public Implicit() {
        }
    }

    public class Delegating extends B {
        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        public Delegating() {
            this(1);
        }

        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        public Delegating(int a) {
            super();
        }
    }

    public class Middle extends B {
    }

    public class Chained extends Middle {
        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        public Chained() {
        }
    }

    /**
     * The first constructor passes SuperclassEnclosingInstance.this to the second one. The second
     * one passes its parameter as the enclosing instance of the superclass part with o.super()
     * (JLS 8.8.7.1).
     */
    public class QualifiedThis extends B {
        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        public QualifiedThis() {
            this(SuperclassEnclosingInstance.this);
        }

        /*@ public normal_behavior
          @ requires o != null;
          @ ensures true;
          @ assignable \nothing;
          @*/
        public QualifiedThis(SuperclassEnclosingInstance o) {
            o.super();
        }
    }

    /**
     * An inner class of an inner class. The superclass part of Deep gets the enclosing instance
     * of D.
     */
    public class D {
        public class Deep extends B {
            /*@ public normal_behavior
              @ ensures true;
              @ assignable \nothing;
              @*/
            public Deep() {
            }
        }
    }

    /*@ public normal_behavior
      @ ensures \result == v;
      @*/
    public int viaImplicit() {
        Implicit c = new Implicit();
        return c.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v + 1;
      @*/
    public int viaImplicitWrong() {
        Implicit c = new Implicit();
        return c.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v;
      @*/
    public int viaDelegation() {
        Delegating c = new Delegating();
        return c.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v;
      @*/
    public int viaChain() {
        Chained c = new Chained();
        return c.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v;
      @*/
    public int viaNesting() {
        D d = new D();
        D.Deep p = d.new Deep();
        return p.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v + 1;
      @*/
    public int viaNestingWrong() {
        D d = new D();
        D.Deep p = d.new Deep();
        return p.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v;
      @*/
    public int viaQualifiedThis() {
        QualifiedThis c = new QualifiedThis();
        return c.outer();
    }

    /*@ public normal_behavior
      @ ensures \result == v + 1;
      @*/
    public int viaQualifiedThisWrong() {
        QualifiedThis c = new QualifiedThis();
        return c.outer();
    }

    /*@ public normal_behavior
      @ requires o != null;
      @ ensures \result == o.v;
      @*/
    public static int viaQualified(SuperclassEnclosingInstance o) {
        SuperclassEnclosingInstanceTop t = new SuperclassEnclosingInstanceTop(o);
        return t.outer();
    }

    /*@ public normal_behavior
      @ requires o != null;
      @ ensures \result == o.v + 1;
      @*/
    public static int viaQualifiedWrong(SuperclassEnclosingInstance o) {
        SuperclassEnclosingInstanceTop t = new SuperclassEnclosingInstanceTop(o);
        return t.outer();
    }
}

/** A top-level class that extends the inner class with o.super(). */
final class SuperclassEnclosingInstanceTop extends SuperclassEnclosingInstance.B {
    /*@ public normal_behavior
      @ requires o != null;
      @ ensures true;
      @ assignable \nothing;
      @*/
    SuperclassEnclosingInstanceTop(SuperclassEnclosingInstance o) {
        o.super();
    }
}
