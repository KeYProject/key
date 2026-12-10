/**
 * An instance creation new C() without qualifier, where C is a private member class and the
 * creation stands in a subclass of the class that declares C. The enclosing instance is the
 * instance of the innermost enclosing class that has C as a member (JLS 15.9.2). A private member
 * class is not inherited (JLS 8.5), so this class is the declaring class. The code that javac
 * generates passes the instance of the subclass.
 */
public class CreationPrivateMember {
    int id;

    CreationPrivateMember(int id) {
        this.id = id;
    }

    private class C {
        /*@ public normal_behavior
          @ ensures true;
          @ assignable \nothing;
          @*/
        C() {
        }

        final int outer() {
            return id;
        }
    }

    class Mid extends CreationPrivateMember {
        Mid() {
            super(2);
        }

        class In {
            final int make() {
                return new C().outer();
            }
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int declaringClass() {
        CreationPrivateMember o = new CreationPrivateMember(1);
        Mid m = o.new Mid();
        return m.new In().make();
    }

    // Wrong: C is no member of Mid, so the Mid object is not the enclosing instance. A program
    // compiled by javac returns 2.
    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int subclassWrong() {
        CreationPrivateMember o = new CreationPrivateMember(1);
        Mid m = o.new Mid();
        return m.new In().make();
    }
}
