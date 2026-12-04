/**
 * Arguments of this(...) in a constructor of an inner class that use the enclosing instance. The
 * arguments are evaluated before the delegated constructor stores the enclosing instance in the
 * new object (JLS 8.8.7.1). They reach the enclosing instance through the constructor parameter,
 * as in the code that javac generates.
 */
public class DelegationArguments {
    int x = 7;

    final int get() {
        return x + 1;
    }

    public final class In {
        int v;
        DelegationArguments o;

        In(int a) {
            v = a;
        }

        In(DelegationArguments p, int a) {
            o = p;
            v = a;
        }

        In() {
            this(x);
        }

        In(boolean b) {
            this(DelegationArguments.this.x * 10);
        }

        In(char c) {
            this(get() * 100);
        }

        In(long l) {
            this(DelegationArguments.this, 1000);
        }
    }

    /**
     * An inner class of an inner class. The argument uses fields of both enclosing instances.
     */
    public final class A {
        int y = 3;

        public final class B {
            int v;

            B(int a) {
                v = a;
            }

            B() {
                this(x * 10 + y);
            }
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 11877;
      @*/
    public static int arguments() {
        DelegationArguments p = new DelegationArguments();
        In d = p.new In(1L);
        return p.new In().v + p.new In(true).v + p.new In('c').v + d.v + (d.o == p ? 10000 : 0);
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int argumentsWrong() {
        DelegationArguments p = new DelegationArguments();
        In d = p.new In(1L);
        return p.new In().v + p.new In(true).v + p.new In('c').v + d.v + (d.o == p ? 10000 : 0);
    }

    /*@ public normal_behavior
      @ ensures \result == 73;
      @*/
    public static int twoLevels() {
        DelegationArguments p = new DelegationArguments();
        A.B b = p.new A().new B();
        return b.v;
    }

    /*@ public normal_behavior
      @ ensures \result == 10;
      @*/
    public static int twoLevelsWrong() {
        DelegationArguments p = new DelegationArguments();
        A.B b = p.new A().new B();
        return b.v;
    }
}
