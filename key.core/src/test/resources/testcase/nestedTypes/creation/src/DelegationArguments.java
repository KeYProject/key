/**
 * Arguments of this(...) in a constructor of an inner class that use the enclosing instance. The
 * enclosing instance of the new object is fixed when the object is created (JLS 8.1.3, 15.9.2).
 * The arguments of this(...) use that instance.
 */
public class DelegationArguments extends DelegationArgumentsBase {
    int x = 7;

    final int get() {
        return x + 1;
    }

    int base() {
        return 30;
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

    /**
     * An inner class that an argument of this(...) creates without qualifier.
     */
    public final class Value {
        int val() {
            return x;
        }
    }

    /**
     * The argument of this(...) creates an inner class of the enclosing class without qualifier.
     * The enclosing instance of the new Value is the enclosing instance of the Creating object
     * (JLS 15.9.2).
     */
    public class Creating {
        int v;

        Creating(Value d) {
            v = d.val();
        }

        Creating() {
            this(new Value());
        }
    }

    /**
     * The delegating constructor of Creating runs as the superclass constructor. The enclosing
     * instance with respect to Creating is fixed when that constructor is invoked (JLS 8.8.7.1).
     */
    public final class CreatingSub extends Creating {
        CreatingSub() {
            super();
        }
    }

    /**
     * The argument of this(...) calls a method through DelegationArguments.super. The method of
     * the superclass is executed on the enclosing instance.
     */
    public final class SuperCalling {
        int v;

        SuperCalling(int a) {
            v = a;
        }

        SuperCalling() {
            this(DelegationArguments.super.base());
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

    /*@ public normal_behavior
      @ ensures \result == 7;
      @*/
    public static int creation() {
        DelegationArguments p = new DelegationArguments();
        return p.new Creating().v;
    }

    // Wrong: Java returns 7 and throws no exception.
    /*@ public exceptional_behavior
      @ signals_only NullPointerException;
      @*/
    public static int creationWrong() {
        DelegationArguments p = new DelegationArguments();
        return p.new Creating().v;
    }

    /*@ public normal_behavior
      @ ensures \result == 7;
      @*/
    public static int creationBySuperclassConstructor() {
        DelegationArguments p = new DelegationArguments();
        return p.new CreatingSub().v;
    }

    // Wrong: Java returns 7 and throws no exception.
    /*@ public exceptional_behavior
      @ signals_only NullPointerException;
      @*/
    public static int creationBySuperclassConstructorWrong() {
        DelegationArguments p = new DelegationArguments();
        return p.new CreatingSub().v;
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public static int superCall() {
        DelegationArguments p = new DelegationArguments();
        return p.new SuperCalling().v;
    }

    // Wrong: Java returns 3 and throws no exception.
    /*@ public exceptional_behavior
      @ signals_only NullPointerException;
      @*/
    public static int superCallWrong() {
        DelegationArguments p = new DelegationArguments();
        return p.new SuperCalling().v;
    }
}

class DelegationArgumentsBase {
    int base() {
        return 3;
    }
}
