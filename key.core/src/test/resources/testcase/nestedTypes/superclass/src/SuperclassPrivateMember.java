/**
 * A constructor call super() without qualifier, where the superclass S is a private member class
 * and the subclass stands in a subclass of the class that declares S. The enclosing instance of
 * the superclass part is the instance of the innermost enclosing class that has S as a member
 * (JLS 8.8.7.1). A private member class is not inherited (JLS 8.5), so this class is the
 * declaring class. The code that javac generates passes the instance of the subclass.
 */
public class SuperclassPrivateMember {
    int v;

    private class S {
        final int outer() {
            return SuperclassPrivateMember.this.v;
        }
    }

    public class O extends SuperclassPrivateMember {
        public class C extends S {
            /*@ public normal_behavior
              @ ensures true;
              @ assignable \nothing;
              @*/
            public C() {
            }
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int declaringClass() {
        SuperclassPrivateMember t = new SuperclassPrivateMember();
        t.v = 1;
        O o = t.new O();
        o.v = 2;
        O.C c = o.new C();
        return c.outer();
    }

    // Wrong: S is no member of O, so the O object is not the enclosing instance of the superclass
    // part. A program compiled by javac returns 2.
    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int subclassWrong() {
        SuperclassPrivateMember t = new SuperclassPrivateMember();
        t.v = 1;
        O o = t.new O();
        o.v = 2;
        O.C c = o.new C();
        return c.outer();
    }
}
